import Dec2026Bounds.OddIntervalColoring.Replay45H133
import Dec2026Bounds.OddIntervalColoring.Replay45H134
import Dec2026Bounds.OddIntervalColoring.Replay45H135

namespace OddIntervalColoring

/-- The three possible oriented total heights at order 45 are all inconsistent. -/
theorem obstruction_order45 (E : EventPathData 45 4 (V 45)) : False := by
  obtain ⟨hl,hu⟩ := finite_H45 E
  rcases (by omega : E.C 45 = 133 ∨ E.C 45 = 134 ∨ E.C 45 = 135) with h|h|h
  · exact replay45H133 E h
  · exact replay45H134 E h
  · exact replay45H135 E h

#print axioms obstruction_order45
end OddIntervalColoring
