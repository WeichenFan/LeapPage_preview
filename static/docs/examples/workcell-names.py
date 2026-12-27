from leapharness.adapters.isaac.setups import (
    workcell_arm_names, workcell_robot_names,
)

cell = {"robots": [{"name": "left"}, {"name": "right"}],
        "support_arm": {"name": "support"}}
print(workcell_arm_names(cell))
print(workcell_robot_names(cell))