import ProgressControls
import ProgressReceiver
import ProgressLayout
import ProgressHistory
import ProgressStale
import ProgressLock
import ProgressResult
import ProgressEvaluate
import ProgressReread

/-! One transitive replay root, including examples and negative
controls. Signatures and the kernel axiom reports are saved by check.py. -/
namespace Q1.Progress

#check noStall
#check eventuallyComplete
#check Run.localChange
#check localPath
#check executable
#check productive
#check completionFrom
#check Run.Fair.terminates
#check Run.workers_iff
#check Run.workerFinish
#check Run.actualFinish
#check Pair.Trace.remains
#check Pair.continuation
#check Pair.Trace.actualFinish
#check Pair.runLaunch
#check Cases.withoutVisibility
#check Cases.Vote.obstructed
#check Cases.Vote.realMiss
#check Cases.withoutScheduling
#check Cases.withoutDelivery
#check Cases.withoutApplication
#check Cases.withoutCopies
#check Cases.Receiver.stuck
#check World.nvlAcquire
#check World.rdmaAcquire
#check Cases.withoutHolder
#check Cases.Pressure.slowReader
#check Cases.Pressure.oldAndNew
#check Layout.endpoints
#check Layout.distinct
#check Evaluate.probe_replays

#print axioms noStall
#print axioms Run.Fair.terminates
#print axioms Run.workers_iff
#print axioms Cases.Vote.obstructed
#print axioms localPath
#print axioms Run.actualFinish
#print axioms Pair.continuation
#print axioms Pair.Trace.actualFinish
#print axioms Pair.runLaunch
#print axioms Cases.launches
#print axioms Cases.noFinalFlush

end Q1.Progress
