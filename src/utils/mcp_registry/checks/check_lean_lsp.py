#!/usr/bin/env python3
"""lean-lsp-mcp 健康检查"""

import json
import subprocess
import sys
import time


def main():
    result = {
        "tool": "lean-lsp-mcp",
        "status": "unavailable",
        "version": "unknown",
        "details": "",
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }

    try:
        proc = subprocess.run(
            ["npx", "lean-lsp-mcp", "--version"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if proc.returncode == 0:
            result["status"] = "healthy"
            result["version"] = proc.stdout.strip()
            result["details"] = "lean-lsp-mcp 可用"
        else:
            result["details"] = f"lean-lsp-mcp --version 失败: {proc.stderr.strip()[:200]}"
    except FileNotFoundError:
        result["details"] = "npx 未找到，请安装 Node.js"
    except subprocess.TimeoutExpired:
        result["details"] = "lean-lsp-mcp --version 超时"

    print(json.dumps(result, ensure_ascii=False))
    sys.exit(0 if result["status"] == "healthy" else 1)


if __name__ == "__main__":
    main()
