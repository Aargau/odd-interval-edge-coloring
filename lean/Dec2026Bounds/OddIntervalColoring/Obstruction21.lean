import Dec2026Bounds.OddIntervalColoring.Replay21H50
import Dec2026Bounds.OddIntervalColoring.Replay21H51
import Dec2026Bounds.OddIntervalColoring.Replay21H52

namespace OddIntervalColoring

/-- The three possible oriented total heights at order 21 are all inconsistent. -/
theorem obstruction_order21 (E : EventPathData 21 3 (V 21)) : False := by
  obtain ⟨hl,hu⟩ := finite_H21 E
  rcases (by omega : E.C 21 = 50 ∨ E.C 21 = 51 ∨ E.C 21 = 52) with h|h|h
  · exact replay21H50 E h
  · exact replay21H51 E h
  · exact replay21H52 E h

#print axioms obstruction_order21
end OddIntervalColoring
