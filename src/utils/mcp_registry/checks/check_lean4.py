#!/usr/bin/env python3
"""Lean 4 健康检查"""

import json
import subprocess
import sys
import time


def main():
    result = {
        "tool": "lean4",
        "status": "unavailable",
        "version": "unknown",
        "details": "",
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }

    try:
        proc = subprocess.run(
            ["lean", "--version"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        if proc.returncode == 0:
            version_line = proc.stdout.strip().split("\n")[0]
            result["status"] = "healthy"
            result["version"] = version_line
            result["details"] = "lean --version OK"
        else:
            result["details"] = f"lean --version 失败: {proc.stderr.strip()}"
    except FileNotFoundError:
        result["details"] = "lean 命令未找到，请安装 elan + Lean 4"
    except subprocess.TimeoutExpired:
        result["details"] = "lean --version 超时"

    print(json.dumps(result, ensure_ascii=False))
    sys.exit(0 if result["status"] == "healthy" else 1)


if __name__ == "__main__":
    main()
