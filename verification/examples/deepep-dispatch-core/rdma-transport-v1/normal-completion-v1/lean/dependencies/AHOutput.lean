import AHLog

/-! Format the measurement without invoking a second driver. Locations
are absolute attempt numbers on the original paired trace. -/
namespace Q1.Progress.CreditBridge.Lift.Measure
open Lean (Json toJson)

def record (e : Event) : Json :=
  Json.arr #[toJson e.clock,toJson e.channel.val,toJson e.destination.val,
    toJson (e.source.map Fin.val),toJson e.kind,toJson e.tags]

def totals (l : Launch) (q : Pair.State) (c : D) : Json :=
  let a := l.slice c
  let w := q c
  let links (f : D → S → Nat) := (List.finRange 2).flatMap fun s =>
    (List.finRange 2).map fun d => f d s
  let rows (f : D → R → Nat) := (List.finRange 2).flatMap fun d =>
    (List.finRange 8).map fun r => f d r
  Json.mkObj [("first",toJson ((List.finRange 2).map a.first)),
    ("count",toJson ((List.finRange 2).map a.count)),
    ("total",toJson (links a.total)),("rows",toJson (rows a.rows)),
    ("sent",toJson (links fun d s => (w.wire d s).sent)),
    ("published",toJson (links w.tails)),("issued",toJson (links fun d s => (w.scan d).issued s)),
    ("applied",toJson (links fun d s => (w.wire d s).applied)),
    ("heads",toJson (rows fun d r => (w.ports d r).head)),
    ("reports",toJson ((List.finRange 2).map fun s => rows fun d r => (w.ports d r).report s)),
    ("queues",toJson (links fun d s => (w.wire d s).grants.length + (w.wire d s).data.length))]

def render (name : String) (l : Launch) (fuel : Nat) (x : Sample (List Event)) : String :=
  (Json.mkObj [("name",toJson name),("clock",toJson x.clock),("fuel",toJson fuel),
      ("period",toJson (Pair.order l).length),("done",toJson (done l x.world)),
      ("channels",toJson ((List.finRange 2).map (totals l x.world))),
      ("events",Json.arr (x.log.reverse.map record).toArray)]).compress

def printRun (name : String) (l : Launch) (fuel : Nat) :=
  IO.println (render name l fuel (log l fuel))

end Q1.Progress.CreditBridge.Lift.Measure
