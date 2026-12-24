module

public import CoreLean.WilsonLoop.GaugeGroup.IrrepCharacter
public import CoreLean.WilsonLoop.Proof.LoopSymmetry

@[expose] public section

/-!
# The conjugate representation and the conjugate ensemble

The character `χ̄` conjugate to the character `χ` of an irreducible unitary representation `π`
is the character of the conjugate representation `π̄`, whose matrices are the complex conjugates
of those of `π` ([WL], before `cor:symmetries`).  The ensemble `𝒞̄` consists of the loops of `𝒞`
with the conjugate characters, and `W_{𝒞̄}` is the complex conjugate of `W_𝒞` ([WL]
`eq:reflected-loop`).

## Main definitions

* `CoreLean.WilsonLoop.Irrep.conj`: the conjugate representation.
* `CoreLean.WilsonLoop.Ensemble.conj`: the ensemble with the conjugate characters.

## Main results

* `CoreLean.WilsonLoop.Irrep.conj_character`: `χ̄(g)` is the complex conjugate of `χ(g)`.
* `CoreLean.WilsonLoop.Irrep.conj_character_eq_character_inv`: `χ̄(g) = χ(g⁻¹)`, the analogue of
  Mathlib's `Representation.char_dual`.
* `CoreLean.WilsonLoop.Ensemble.observable_conj`: `W_{𝒞̄}` is the complex conjugate of `W_𝒞`.
* `CoreLean.WilsonLoop.Ensemble.expect_observable_conj`: `𝔼[W_{𝒞̄}]` is the complex conjugate of
  `𝔼[W_𝒞]`.
-/

open scoped ComplexConjugate

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-- The entrywise complex conjugate of a unitary matrix, as a homomorphism of the unitary
group. -/
def unitaryConj (d : ℕ) : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin d) ℂ where
  toFun A := ⟨(A : Matrix (Fin d) (Fin d) ℂ).map conj, by
    have hA := A.2
    rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
    have e : star ((A : Matrix (Fin d) (Fin d) ℂ).map conj) =
        (star (A : Matrix (Fin d) (Fin d) ℂ)).map conj := by
      ext i j
      simp [Matrix.star_apply]
    rw [e, ← Matrix.map_mul]
    simp [Matrix.map_one]⟩
  map_one' := Subtype.ext (by simp [Matrix.map_one])
  map_mul' A B := Subtype.ext (by simp [Matrix.map_mul])

@[simp] theorem coe_unitaryConj {d : ℕ} (A : Matrix.unitaryGroup (Fin d) ℂ) :
    (unitaryConj d A : Matrix (Fin d) (Fin d) ℂ) = (A : Matrix (Fin d) (Fin d) ℂ).map conj :=
  rfl

theorem continuous_unitaryConj (d : ℕ) : Continuous (unitaryConj d) :=
  Continuous.subtype_mk (by
    refine continuous_matrix fun i j ↦ ?_
    exact Complex.continuous_conj.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))) _

/-- The conjugate representation `π̄` ([WL], before `cor:symmetries`). -/
def Irrep.conj (π : Irrep G) : Irrep G where
  dim := π.dim
  dim_pos := π.dim_pos
  toHom := (unitaryConj π.dim).comp π.toHom
  continuous_toHom := (continuous_unitaryConj π.dim).comp π.continuous_toHom
  irreducible := by
    intro W hW
    -- the complex conjugate of `W` is invariant under `π`
    let W' : Submodule ℂ (Fin π.dim → ℂ) :=
      { carrier := {v | (fun i ↦ conj (v i)) ∈ W}
        add_mem' := fun {v w} hv hw ↦ by
          have := W.add_mem hv hw
          simpa [Pi.add_def] using this
        zero_mem' := by
          have e : (fun i : Fin π.dim ↦ conj ((0 : Fin π.dim → ℂ) i)) = 0 := by
            funext i; simp
          change (fun i : Fin π.dim ↦ conj ((0 : Fin π.dim → ℂ) i)) ∈ W
          rw [e]
          exact W.zero_mem
        smul_mem' := fun c v hv ↦ by
          have := W.smul_mem (conj c) hv
          simpa [Pi.smul_def] using this }
    have hmem : ∀ v, v ∈ W ↔ (fun i ↦ conj (v i)) ∈ W' := fun v ↦ by
      change v ∈ W ↔ (fun i ↦ conj (conj (v i))) ∈ W
      simp
    have hW' : ∀ g : G.carrier, ∀ v ∈ W',
        (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec v ∈ W' := by
      intro g v hv
      have h := hW g _ hv
      change (fun i ↦ conj ((π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec v i)) ∈ W
      convert h using 1
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum]
    rcases π.irreducible W' hW' with h | h
    · left
      refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
      have := (hmem v).1 hv
      rw [h, Submodule.mem_bot] at this
      funext i
      simpa using congrFun this i
    · right
      refine Submodule.eq_top_iff'.2 fun v ↦ (hmem v).2 ?_
      rw [h]
      exact Submodule.mem_top

@[simp] theorem Irrep.dim_conj (π : Irrep G) : π.conj.dim = π.dim := rfl

/-- `χ̄(g)` is the complex conjugate of `χ(g)`. -/
@[simp] theorem Irrep.conj_character (π : Irrep G) (g : G.carrier) :
    π.conj.character g = conj (π.character g) := by
  change ntr ((π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).map conj) = _
  simp [Irrep.character, ntr, Matrix.trace, map_sum]

/-- `χ̄(g) = χ(g⁻¹)`: the conjugate of a unitary representation has the character of its dual
(Mathlib's `Representation.char_dual`), by `Irrep.character_inv`. -/
theorem Irrep.conj_character_eq_character_inv (π : Irrep G) (g : G.carrier) :
    π.conj.character g = π.character g⁻¹ := by
  rw [Irrep.conj_character, Irrep.character_inv]

/-- The ensemble `𝒞̄` of the loops of `𝒞` with the conjugate characters ([WL], before
`cor:symmetries`). -/
def Ensemble.conj (E : Ensemble n G) : Ensemble n G where
  loops := E.loops.map fun p ↦ (p.1, p.2.conj)
  ne_nil := by simpa using E.ne_nil
  disjoint := List.pairwise_map.2 E.disjoint

/-- `W_{𝒞̄}` is the complex conjugate of `W_𝒞`. -/
theorem Ensemble.observable_conj (E : Ensemble n G) (r : ℕ) (V : GField G (r * n)) :
    E.conj.observable r V = conj (E.observable r V) := by
  simp only [Ensemble.observable, Ensemble.conj, List.map_map, Function.comp_def,
    Irrep.conj_character, map_list_prod]

/-- `𝔼[W_{𝒞̄}]` is the complex conjugate of `𝔼[W_𝒞]`. -/
theorem Ensemble.expect_observable_conj [CompactSpace G.carrier] (E : Ensemble n G) (r : ℕ)
    [NeZero (r * n)] (β : ℝ) :
    expect G (r * n) β (E.conj.observable r) = conj (expect G (r * n) β (E.observable r)) := by
  rw [← expect_conj]
  exact congrArg _ (funext fun V ↦ E.observable_conj r V)

end WilsonLoop

end CoreLean
