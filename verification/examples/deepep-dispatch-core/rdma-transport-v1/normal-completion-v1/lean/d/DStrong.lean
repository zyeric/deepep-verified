import DSingle
import DAllCuts

/-! Check the general launch and supplied-prefix entries separately
from the concrete wrapped witness and its reference parameters. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 85000000
#dispatch_inventory
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.fromHistory
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.runOnce
#dispatch_reach Q1.Progress.Output.Dispatch.Closed.criterion
