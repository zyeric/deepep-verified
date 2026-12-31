import DEntrance
import DFinal
import DActual

/-! Check actual loaded paths and original proof dependency closures. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 85000000
#dispatch_inventory
#dispatch_reach Q1.Progress.Output.Dispatch.Wrap.dispatch
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.observed
