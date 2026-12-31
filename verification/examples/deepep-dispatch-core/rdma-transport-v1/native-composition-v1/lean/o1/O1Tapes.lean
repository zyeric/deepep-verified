import BPair
import O1Core

namespace Q1.Progress.Output.Tapes
def twin : Launch where
  length _ := 1
  cut _ := 1
  mask _ d _ := if d = 0 then 1 else 0

def prep (s : S) : List Site :=
  [.start s 0, .mark s 0 0, .mark s 0 0, .submit 0 s]

def batch (s : S) : List Site :=
  [.deliver 0 s] ++ List.replicate 6 (.run 0 0) ++
  [.waitCopy 0 0, .run 0 0, .run 0 0, .receive 0 0, .finishRead 0 0]

def tape (a b : S) := (prep 0 ++ prep 1 ++ batch a ++ batch b).map
  (fun k => Choice.mk 0 (fresh k))

def left := Native.extend twin (tape 0 1)
def right := Native.extend twin (tape 1 0)
def showRun (v : Pair.Trace twin) :=
  let t := sample (twin.slice 0) 0 0 (v.channel 0).offer 32
  (t.marks,t.entries 0 0,(t.state.ports 0 0).done)
#eval showRun left
#eval showRun right
end Q1.Progress.Output.Tapes
