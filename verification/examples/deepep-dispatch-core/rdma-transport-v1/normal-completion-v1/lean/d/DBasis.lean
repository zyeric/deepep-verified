import DGiven
import DSeparated
import DActualBatch
import DStable
import DLagExact
import DInspect
import DReach

/-! Check actual loaded paths and original proof dependency closures. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 85000000
#dispatch_inventory
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.given
#dispatch_reach Q1.Progress.Output.DispatchNegative.Now.projected
#dispatch_reach Q1.Progress.Output.Dispatch.Wrap.Separate.control
#dispatch_reach Q1.Progress.Output.DispatchNegative.Lag.noExactDecoder
#dispatch_reach Q1.Progress.Output.Dispatch.CompletedCuts.simultaneous
