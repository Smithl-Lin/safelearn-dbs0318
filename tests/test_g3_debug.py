"""Quick debug: verify_tactic raw output"""
import sys, os, subprocess, re, tempfile
from pathlib import Path

sys.path.insert(0, r"C:\Users\smith\ai_math_project")
os.environ["PYTHONIOENCODING"] = "utf-8"

from src.utils.auto_prover.config import LeanREPLConfig
from src.utils.auto_prover.lean_repl import LeanREPL

config = LeanREPLConfig(
    project_root=Path(r"C:\Users\smith\ai_math_project\src\lean4"),
    command_timeout=60.0,
)
repl = LeanREPL(config)
test_file = Path(r"C:\Users\smith\ai_math_project\src\lean4\AIMath\L4\test_sorry.lean")

# Parse sorry locations
locations = repl.parse_sorry_locations(test_file)
loc = [l for l in locations if l.theorem_name == "test_arith_1"][0]
print(f"Sorry at line {loc.line}, theorem {loc.theorem_name}")

# Manually do what verify_tactic does
content = test_file.read_text(encoding="utf-8")
lines = content.split("\n")
target_idx = loc.line - 1
original = lines[target_idx]
print(f"Original line {loc.line}: [{original}]")

# Replace sorry with tactic
tactic = "intro n; omega"
indent = len(original) - len(original.lstrip())
indented_tactic = tactic.replace("\n", "\n" + " " * indent)
lines[target_idx] = original.replace("sorry", indented_tactic, 1)
print(f"Modified line {loc.line}: [{lines[target_idx]}]")

# Write temp file
temp_file = Path(repl._temp_dir) / "debug_verify.lean"
temp_file.write_text("\n".join(lines), encoding="utf-8")
print(f"Temp file: {temp_file}")
print(f"Temp file contents (lines {target_idx-1} to {target_idx+3}):")
for i in range(max(0, target_idx-1), min(len(lines), target_idx+3)):
    print(f"  {i+1}: {lines[i]}")

# Run Lean
result = subprocess.run(
    [repl._lake_exe, "env", "lean", str(temp_file)],
    capture_output=True, text=True,
    timeout=60,
    cwd=str(repl.project_root),
    encoding="utf-8",
)
print(f"\nLean returncode: {result.returncode}")
print(f"Lean stderr:\n{result.stderr}")
print(f"Lean stdout:\n{result.stdout}")

# Check what line-based detection sees
combined = result.stderr + result.stdout
target_line = loc.line
print(f"\n--- Line-based detection (target_line={target_line}) ---")
for out_line in combined.split("\n"):
    line_match = re.match(r'.*?:(\d+):\d+:', out_line)
    if line_match:
        msg_line = int(line_match.group(1))
        is_target = abs(msg_line - target_line) <= 3
        print(f"  msg_line={msg_line}, target={target_line}, is_target={is_target}: {out_line.strip()}")

repl.cleanup()
