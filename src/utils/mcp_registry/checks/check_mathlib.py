#!/usr/bin/env python3
"""Mathlib4 健康检查 — 验证lake build可用且Mathlib已缓存"""

import json
import subprocess
import sys
import time
from pathlib import Path


def main():
    result = {
        "tool": "mathlib4",
        "status": "unavailable",
        "version": "unknown",
        "details": "",
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }

    lean4_dir = Path(__file__).parent.parent.parent.parent / "lean4"
    lakefile = lean4_dir / "lakefile.toml"

    if not lakefile.exists():
        result["details"] = f"lakefile.toml 未找到: {lakefile}"
        print(json.dumps(result, ensure_ascii=False))
        sys.exit(1)

    try:
        proc = subprocess.run(
            ["lake", "env", "printPaths"],
            capture_output=True,
            text=True,
            timeout=30,
            cwd=str(lean4_dir),
        )
        if proc.returncode == 0:
            result["status"] = "healthy"
            result["details"] = "lake env printPaths OK; Mathlib可用"
        else:
            result["status"] = "degraded"
            result["details"] = f"lake env printPaths 失败 (可能需要 lake build): {proc.stderr.strip()[:200]}"
    except FileNotFoundError:
        result["details"] = "lake 命令未找到"
    except subprocess.TimeoutExpired:
        result["details"] = "lake env printPaths 超时"

    print(json.dumps(result, ensure_ascii=False))
    sys.exit(0 if result["status"] == "healthy" else 1)


if __name__ == "__main__":
    main()
