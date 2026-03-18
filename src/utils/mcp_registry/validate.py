#!/usr/bin/env python3
"""MCP工具注册验证器

用法:
    python validate.py                    # 验证所有工具
    python validate.py --tool lean4       # 验证单个工具
    python validate.py --level L2         # 验证某Level所需的所有工具
    python validate.py --layer core       # 验证某层所有工具
"""

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

try:
    import tomllib
except ImportError:
    try:
        import tomli as tomllib
    except ImportError:
        print("ERROR: 需要 Python 3.11+ (内置tomllib) 或安装 tomli: pip install tomli")
        sys.exit(1)


REGISTRY_PATH = Path(__file__).parent / "registry.toml"
CHECKS_DIR = Path(__file__).parent / "checks"
LEVEL_ORDER = ["L1", "L2", "L3", "L4", "L5"]


def load_registry() -> dict:
    with open(REGISTRY_PATH, "rb") as f:
        return tomllib.load(f)


def run_health_check(tool_name: str, tool_config: dict) -> dict:
    """运行单个工具的健康检查脚本"""
    check_script = CHECKS_DIR / Path(tool_config["health_check"]).name
    result = {
        "tool": tool_name,
        "status": "unavailable",
        "version": tool_config.get("version", "unknown"),
        "details": "",
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }

    if not check_script.exists():
        result["details"] = f"健康检查脚本不存在: {check_script}"
        result["status"] = "degraded"
        return result

    try:
        proc = subprocess.run(
            [sys.executable, str(check_script)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if proc.returncode == 0:
            try:
                check_result = json.loads(proc.stdout)
                result.update(check_result)
            except json.JSONDecodeError:
                result["status"] = "healthy"
                result["details"] = proc.stdout.strip()
        else:
            result["status"] = "unavailable"
            result["details"] = proc.stderr.strip() or proc.stdout.strip()
    except subprocess.TimeoutExpired:
        result["details"] = "健康检查超时 (>30s)"
    except FileNotFoundError:
        result["details"] = f"Python解释器未找到: {sys.executable}"

    return result


def filter_tools(registry: dict, tool_name: str = None, level: str = None, layer: str = None) -> dict:
    """按条件过滤工具"""
    tools = registry.get("tools", {})
    filtered = {}

    for name, config in tools.items():
        if tool_name and name != tool_name:
            continue
        if layer and config.get("layer") != layer:
            continue
        if level:
            level_min = config.get("level_min", "L1")
            level_max = config.get("level_max", "L5")
            min_idx = LEVEL_ORDER.index(level_min)
            max_idx = LEVEL_ORDER.index(level_max)
            target_idx = LEVEL_ORDER.index(level)
            if not (min_idx <= target_idx <= max_idx):
                continue
        filtered[name] = config

    return filtered


def check_dependencies(tool_name: str, tool_config: dict, all_results: dict) -> list:
    """检查工具依赖是否满足"""
    issues = []
    depends_on = tool_config.get("depends_on", [])
    for dep in depends_on:
        if dep in all_results and all_results[dep]["status"] == "unavailable":
            issues.append(f"依赖 {dep} 不可用")
    return issues


def main():
    parser = argparse.ArgumentParser(description="MCP工具注册验证器")
    parser.add_argument("--tool", help="验证指定工具")
    parser.add_argument("--level", choices=LEVEL_ORDER, help="验证指定Level所需工具")
    parser.add_argument("--layer", choices=["core", "extension", "experimental"], help="验证指定层工具")
    parser.add_argument("--json", action="store_true", help="JSON格式输出")
    args = parser.parse_args()

    registry = load_registry()
    tools = filter_tools(registry, tool_name=args.tool, level=args.level, layer=args.layer)

    if not tools:
        print(f"未找到匹配的工具 (tool={args.tool}, level={args.level}, layer={args.layer})")
        sys.exit(1)

    results = {}
    all_healthy = True

    for name, config in tools.items():
        result = run_health_check(name, config)
        dep_issues = check_dependencies(name, config, results)
        if dep_issues:
            result["dependency_issues"] = dep_issues
            if result["status"] == "healthy":
                result["status"] = "degraded"
        results[name] = result

        if result["status"] != "healthy":
            if config.get("required", False):
                all_healthy = False

    if args.json:
        print(json.dumps(results, indent=2, ensure_ascii=False))
    else:
        print("=" * 60)
        print("AI Math Proof — 工具健康检查报告")
        print("=" * 60)
        for name, result in results.items():
            status_icon = {"healthy": "[OK]", "degraded": "[!!]", "unavailable": "[XX]"}.get(
                result["status"], "[??]"
            )
            required = tools[name].get("required", False)
            req_tag = " (必需)" if required else " (可选)"
            print(f"  {status_icon} {name}{req_tag}: {result['status']}")
            if result.get("details"):
                print(f"       {result['details']}")
            if result.get("dependency_issues"):
                for issue in result["dependency_issues"]:
                    print(f"       [依赖] {issue}")
        print("=" * 60)
        print(f"结果: {'全部通过' if all_healthy else '存在必需工具异常'}")

    sys.exit(0 if all_healthy else 1)


if __name__ == "__main__":
    main()
