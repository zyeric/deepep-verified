import DExports
import DReach
import DInspect

/-! Audit the supplied-graph endpoints separately from all model witnesses. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 85000000
#dispatch_inventory
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.Supplied.byKey
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.Supplied.exported
