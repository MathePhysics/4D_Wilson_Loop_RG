module

public import CoreLean.LAConn1
public import CoreLean.RemBallCells

@[expose] public section

/-! # The blocks `ballCells` and `stepCells` are wall-connected

The unions of the gauge-fixing and of the Jacobian terms are the `2⁴` cells `ballCells a x`, centred at `(r_ν + j_ν)a`,
`j ∈ {0, 1}⁴`, and the centre `Y_c(□)` of a cube of the step consists of the `4⁴` cells `stepCells`, centred at
`(k_ν + j_ν - 1)Ma_n`, `j ∈ {0, …, 3}⁴`. Both are integer boxes (`int_box_wconn`). -/

open Set

noncomputable section

namespace CoreLean
namespace StepCubes

open Lattices

/-- **The `2⁴` cells `ballCells a x` are wall-connected.** -/
theorem ballCells_wconn {p : ℝ} [Fact (0 < p)] (a : ℝ) (x : Tor p) : WConn a (ballCells a x : Set (Tor p)) := by
  set f : Fin 4 → ℤ := fun ν => ⌊rep p (x ν) / a⌋
  have e : (ballCells a x : Set (Tor p)) =
      latPt a '' {V | ∀ ν, (fun ν (z : ℤ) => f ν ≤ z ∧ z ≤ f ν + 1) ν (V ν)} := by
    ext c
    constructor
    · intro hc
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      refine ⟨fun ν => f ν + ((j ν : ℕ) : ℤ), fun ν => by have := (j ν).isLt; dsimp only; omega, ?_⟩
      funext ν
      simp only [latPt, projT, f]
    · rintro ⟨V, hV, rfl⟩
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun ν => ⟨(V ν - f ν).toNat, by have := hV ν; omega⟩,
        Finset.mem_univ _, ?_⟩)
      funext ν
      have h : ((⌊rep p (x ν) / a⌋ + (((V ν - f ν).toNat : ℕ) : ℤ) : ℤ) : ℝ) = (V ν : ℝ) := by
        have := hV ν; exact_mod_cast (show f ν + (((V ν - f ν).toNat : ℕ) : ℤ) = V ν by dsimp only at this; omega)
      simp only [latPt, projT]
      rw [h]
  rw [e]
  exact int_box_wconn (p := p) a (fun ν (z : ℤ) => f ν ≤ z ∧ z ≤ f ν + 1) fun ν x y z hx hy hxz hzy =>
    ⟨hx.1.trans hxz, hzy.trans hy.2⟩

/-- **The `4⁴` cells of `Y_c(□)` are wall-connected.** -/
theorem stepCells_wconn (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :
    WConn (stepSide S n) (stepCells S n k : Set (Tor (ellT S.L S.mT))) := by
  set f : Fin 4 → ℤ := fun ν => ((k ν : ℕ) : ℤ) - 1
  have e : (stepCells S n k : Set (Tor (ellT S.L S.mT))) =
      latPt (stepSide S n) '' {V | ∀ ν, (fun ν (z : ℤ) => f ν ≤ z ∧ z ≤ f ν + 3) ν (V ν)} := by
    ext c
    constructor
    · intro hc
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      refine ⟨fun ν => f ν + ((j ν : ℕ) : ℤ), fun ν => by have := (j ν).isLt; dsimp only; omega, ?_⟩
      funext ν
      simp only [latPt, projT, f]
      push_cast
      ring_nf
    · rintro ⟨V, hV, rfl⟩
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun ν => ⟨(V ν - f ν).toNat, by have := hV ν; omega⟩,
        Finset.mem_univ _, ?_⟩)
      funext ν
      have h : ((f ν + (((V ν - f ν).toNat : ℕ) : ℤ) : ℤ) : ℝ) = (V ν : ℝ) := by
        have := hV ν; exact_mod_cast (show f ν + (((V ν - f ν).toNat : ℕ) : ℤ) = V ν by dsimp only at this; omega)
      simp only [latPt, projT]
      rw [← h]
      simp only [f]
      push_cast
      ring_nf
  rw [e]
  exact int_box_wconn (p := ellT S.L S.mT) (stepSide S n) (fun ν (z : ℤ) => f ν ≤ z ∧ z ≤ f ν + 3)
    fun ν x y z hx hy hxz hzy => ⟨hx.1.trans hxz, hzy.trans hy.2⟩

end StepCubes
end CoreLean
