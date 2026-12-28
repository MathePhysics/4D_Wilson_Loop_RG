module

public import CoreLean.ParamFieldM
public import CoreLean.ParamLocB
public import CoreLean.ParamLocJ

@[expose] public section

/-!
# `prop:parameter-field`(iv): the potential of a triple on a component

With the lift block-diagonal with respect to `C` and the supports `Z ∩ C` and `Z \ C` at a distance greater than `4`,
the potential splits into a part formed from the `C`-parts of the form, of the linearising step and of its cubic
part, and a part formed from the rests (`pot_split`): the cross terms of the Hessian vanish (`pair_hess_cross_zero`)
and `𝖵₀` is additive (`V0_split`). So the variation of the potential under a change of the `C`-part of its argument
is formed from `C`-data only (`pot_var_local`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The `C`-part of the potential. -/
def potC (hG : G.LieInput) (Z C : Set Torus) (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators (S := S) hG Z)
    (D : Forms → retainedTripleSetRows (S := S) Z → Mat) (Y : Forms) : ℂ :=
  let L := retainedTripleSetLift hG Z op
  let B := L (rowP Z C (D Y))
  V0 (aC S) hG V (formP C Y - B) - pair1 (aC S) (L (rowP Z C (D Y - retainedTripleSetQuadratic Z V Y Y))) J -
    pair1 (aC S) (formP C Y) (hessOp (aC S) hG V B) + 1 / 2 * pair1 (aC S) B (hessOp (aC S) hG V B)

/-- The rest of the potential. -/
def potR (hG : G.LieInput) (Z C : Set Torus) (V : Cfg) (J : Forms) (op : RetainedTripleSetOperators (S := S) hG Z)
    (D : Forms → retainedTripleSetRows (S := S) Z → Mat) (Y : Forms) : ℂ :=
  let L := retainedTripleSetLift hG Z op
  let B := L (rowQ Z C (D Y))
  V0 (aC S) hG V (formQ C Y - B) - pair1 (aC S) (L (rowQ Z C (D Y - retainedTripleSetQuadratic Z V Y Y))) J -
    pair1 (aC S) (formQ C Y) (hessOp (aC S) hG V B) + 1 / 2 * pair1 (aC S) B (hessOp (aC S) hG V B)

/-- **The potential splits into its `C`-part and its rest.** -/
theorem pot_split (hG : G.LieInput) {Z C : Set Torus} (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators (S := S) hG Z) (D : Forms → retainedTripleSetRows (S := S) Z → Mat)
    (hHb : ∀ ν, formP C (retainedTripleSetLift hG Z op ν) = retainedTripleSetLift hG Z op (rowP Z C ν))
    (hLZ : ∀ ν μ x, retainedTripleSetLift hG Z op ν μ x ≠ 0 → S.ef x ∈ Z)
    (hsep : ∀ x w : Fine, (S.ef x ∈ Z ∧ S.ef x ∈ C) → (S.ef w ∈ Z ∧ S.ef w ∉ C) → 4 < Blocks.dinf w x)
    (Y : Forms) (hY : ∀ μ x, Y μ x ≠ 0 → S.ef x ∈ Z) :
    retainedTripleSetPotential hG Z V J op D Y = potC hG Z C V J op D Y + potR hG Z C V J op D Y := by
  unfold retainedTripleSetPotential Vpot potC potR
  simp only
  set L := retainedTripleSetLift hG Z op
  -- the supports
  have hQL : ∀ ν, formQ C (L ν) = L (rowQ Z C ν) := fun ν => by
    rw [formQ_eq_sub, hHb]
    have e := congrArg L (rowP_add_rowQ Z C ν)
    rw [map_add] at e
    rw [← e]; abel
  set R₁ : Set Fine := {x | S.ef x ∈ Z ∧ S.ef x ∈ C}
  set R₂ : Set Fine := {x | S.ef x ∈ Z ∧ S.ef x ∉ C}
  have sP : ∀ A : Forms, (∀ μ x, A μ x ≠ 0 → S.ef x ∈ Z) → ∀ μ x, formP C A μ x ≠ 0 → x ∈ R₁ := fun A hA μ x h => by
    by_cases hx : S.ef x ∈ C
    · simp only [formP, hx, ite_true] at h; exact ⟨hA μ x h, hx⟩
    · simp [formP, hx] at h
  have sQ : ∀ A : Forms, (∀ μ x, A μ x ≠ 0 → S.ef x ∈ Z) → ∀ μ x, formQ C A μ x ≠ 0 → x ∈ R₂ := fun A hA μ x h => by
    by_cases hx : S.ef x ∈ C
    · simp [formQ, hx] at h
    · simp only [formQ, hx, ite_false] at h; exact ⟨hA μ x h, hx⟩
  have hsep' : ∀ x w, x ∈ R₂ → w ∈ R₁ → 4 < Blocks.dinf w x := fun x w hx hw => by
    rw [Blocks.dinf_comm]; exact hsep w x hw hx
  have sLP : ∀ ν μ x, L (rowP Z C ν) μ x ≠ 0 → x ∈ R₁ := fun ν μ x h => by
    rw [← hHb] at h; exact sP _ (hLZ ν) μ x h
  have sLQ : ∀ ν μ x, L (rowQ Z C ν) μ x ≠ 0 → x ∈ R₂ := fun ν μ x h => by
    rw [← hQL] at h; exact sQ _ (hLZ ν) μ x h
  have sYP := sP Y hY
  have sYQ := sQ Y hY
  -- the decompositions
  have hYs : Y = formP C Y + formQ C Y := (formP_add_formQ C Y).symm
  have hL : ∀ ν, L ν = L (rowP Z C ν) + L (rowQ Z C ν) := fun ν => by
    rw [← map_add, rowP_add_rowQ]
  set ν := D Y
  set ν₃ := D Y - retainedTripleSetQuadratic Z V Y Y
  set BC := L (rowP Z C ν)
  set BR := L (rowQ Z C ν)
  have hlin : ∀ A B : Forms, hessOp (aC S) hG V (A + B) = hessOp (aC S) hG V A + hessOp (aC S) hG V B :=
    fun A B => (hessLin (aC S) hG (aC_ne S) V).map_add A B
  have hc1 := pair_hess_cross_zero hG V (formP C Y) BR sYP (sLQ ν) hsep
  have hc2 := pair_hess_cross_zero hG V (formQ C Y) BC sYQ (sLP ν) hsep'
  have hc3 := pair_hess_cross_zero hG V BC BR (sLP ν) (sLQ ν) hsep
  have hc4 := pair_hess_cross_zero hG V BR BC (sLQ ν) (sLP ν) hsep'
  have hV0 : V0 (aC S) hG V (Y - L ν) = V0 (aC S) hG V (formP C Y - BC) + V0 (aC S) hG V (formQ C Y - BR) := by
    have e : Y - L ν = (formP C Y - BC) + (formQ C Y - BR) := by
      rw [hL ν]; conv_lhs => rw [hYs]
      abel
    rw [e]
    refine V0_split hG V _ _ (R₁ := R₁) (R₂ := R₂) (fun μ x h => ?_) (fun μ x h => ?_) hsep
    · by_cases h1 : formP C Y μ x = 0
      · have h2 : BC μ x ≠ 0 := by intro h2; apply h; simp [h1, h2]
        exact sLP ν μ x h2
      · exact sYP μ x h1
    · by_cases h1 : formQ C Y μ x = 0
      · have h2 : BR μ x ≠ 0 := by intro h2; apply h; simp [h1, h2]
        exact sLQ ν μ x h2
      · exact sYQ μ x h1
  have hpY : ∀ W : Forms, pairForm1 (aC S) Y W = pairForm1 (aC S) (formP C Y) W + pairForm1 (aC S) (formQ C Y) W :=
    fun W => by rw [← LinearMap.add_apply, ← map_add, formP_add_formQ]
  rw [hV0, hL ν₃, hL ν]
  simp only [← pairForm1_apply, map_add, LinearMap.add_apply, hlin, hpY]
  rw [hc1, hc2, hc3, hc4]
  ring

/-- **The `C`-part of a supported form is supported on `Z ∩ C`** when no bond of `Z` leaves `C`. -/
theorem formP_mem_inter (hG : G.LieInput) {Z C : Set Torus}
    (hZC : ∀ (x : Fine) (μ : Fin 4), S.ef x ∈ Z → S.ef (x + unit _ μ) ∈ Z → S.ef x ∈ C → S.ef (x + unit _ μ) ∈ C)
    {A : Forms} (hA : A ∈ retainedTripleFineSpace hG Z) : formP C A ∈ retainedTripleFineSpace hG (Z ∩ C) := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨formP C B, ?_⟩
  rw [← hB]
  funext μ x
  have hL : (piF1 hG (S.ef ⁻¹' (Z ∩ C)) (formP C B)) μ x =
      (bondsOf (S.ef ⁻¹' (Z ∩ C)) μ).indicator (fun y => piProj hG (formP C B μ y)) x := rfl
  have hR : (piF1 hG (S.ef ⁻¹' Z) B) μ x = (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun y => piProj hG (B μ y)) x := rfl
  rw [hL]
  by_cases hx : S.ef x ∈ C
  · simp only [formP, hx, ite_true]
    rw [hR]
    by_cases hb : x ∈ bondsOf (S.ef ⁻¹' Z) μ
    · have hb' : x ∈ bondsOf (S.ef ⁻¹' (Z ∩ C)) μ := ⟨⟨hb.1, hx⟩, ⟨hb.2, hZC x μ hb.1 hb.2 hx⟩⟩
      rw [Set.indicator_of_mem hb', Set.indicator_of_mem hb]
      simp only [formP, hx, ite_true]
    · have hb' : x ∉ bondsOf (S.ef ⁻¹' (Z ∩ C)) μ := fun h => hb ⟨h.1.1, h.2.1⟩
      rw [Set.indicator_of_notMem hb', Set.indicator_of_notMem hb]
  · simp only [formP, hx, ite_false]
    have hb' : x ∉ bondsOf (S.ef ⁻¹' (Z ∩ C)) μ := fun h => hx h.1.2
    exact Set.indicator_of_notMem hb' _

omit [NeZero N] in
theorem rowP_sub (Z C : Set Torus) (ν ν' : retainedTripleSetRows (S := S) Z → Mat) :
    rowP Z C (ν - ν') = rowP Z C ν - rowP Z C ν' := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, h]

omit [NeZero N] in
theorem rowQ_sub (Z C : Set Torus) (ν ν' : retainedTripleSetRows (S := S) Z → Mat) :
    rowQ Z C (ν - ν') = rowQ Z C ν - rowQ Z C ν' := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowQ, h]

/-- **The variation of the potential under a change of the `C`-part of its argument is formed from `C`-data.** -/
theorem pot_var_local (hG : G.LieInput) {Z C : Set Torus} (V V' : Cfg) (J J' : Forms)
    (op op' : RetainedTripleSetOperators (S := S) hG Z) (D D' : Forms → retainedTripleSetRows (S := S) Z → Mat)
    (hHb : ∀ ν, formP C (retainedTripleSetLift hG Z op ν) = retainedTripleSetLift hG Z op (rowP Z C ν))
    (hHb' : ∀ ν, formP C (retainedTripleSetLift hG Z op' ν) = retainedTripleSetLift hG Z op' (rowP Z C ν))
    (hLC : ∀ ν, retainedTripleSetLift hG Z op' (rowP Z C ν) = retainedTripleSetLift hG Z op (rowP Z C ν))
    (hsep : ∀ x w : Fine, (S.ef x ∈ Z ∧ S.ef x ∈ C) → (S.ef w ∈ Z ∧ S.ef w ∉ C) → 4 < Blocks.dinf w x)
    (hZC : ∀ (x : Fine) (μ : Fin 4), S.ef x ∈ Z → S.ef (x + unit _ μ) ∈ Z → S.ef x ∈ C → S.ef (x + unit _ μ) ∈ C)
    (hJC : ∀ ν, pair1 (aC S) (retainedTripleSetLift hG Z op (rowP Z C ν)) J =
      pair1 (aC S) (retainedTripleSetLift hG Z op (rowP Z C ν)) J')
    (hHess : ∀ A B : Forms, (∀ μ x, A μ x ≠ 0 → S.ef x ∈ Z ∧ S.ef x ∈ C) →
      pair1 (aC S) A (hessOp (aC S) hG V B) = pair1 (aC S) A (hessOp (aC S) hG V' B))
    (hV0 : ∀ A : Forms, A ∈ retainedTripleFineSpace hG (Z ∩ C) → V0 (aC S) hG V A = V0 (aC S) hG V' A)
    (Y₀ Y₁ Y₀' Y₁' : retainedTripleFineSpace hG Z)
    (hQY : formQ C Y₁.val = formQ C Y₀.val) (hQY' : formQ C Y₁'.val = formQ C Y₀'.val)
    (hP0 : formP C Y₀.val = formP C Y₀'.val) (hP1 : formP C Y₁.val = formP C Y₁'.val)
    (hDQ : rowQ Z C (D Y₁.val) = rowQ Z C (D Y₀.val)) (hDQ' : rowQ Z C (D' Y₁'.val) = rowQ Z C (D' Y₀'.val))
    (hDP0 : rowP Z C (D Y₀.val) = rowP Z C (D' Y₀'.val)) (hDP1 : rowP Z C (D Y₁.val) = rowP Z C (D' Y₁'.val))
    (hQQ : rowQ Z C (retainedTripleSetQuadratic Z V Y₁.val Y₁.val) =
      rowQ Z C (retainedTripleSetQuadratic Z V Y₀.val Y₀.val))
    (hQQ' : rowQ Z C (retainedTripleSetQuadratic Z V' Y₁'.val Y₁'.val) =
      rowQ Z C (retainedTripleSetQuadratic Z V' Y₀'.val Y₀'.val))
    (hQP0 : rowP Z C (retainedTripleSetQuadratic Z V Y₀.val Y₀.val) =
      rowP Z C (retainedTripleSetQuadratic Z V' Y₀'.val Y₀'.val))
    (hQP1 : rowP Z C (retainedTripleSetQuadratic Z V Y₁.val Y₁.val) =
      rowP Z C (retainedTripleSetQuadratic Z V' Y₁'.val Y₁'.val)) :
    retainedTripleSetPotential hG Z V J op D Y₁.val - retainedTripleSetPotential hG Z V J op D Y₀.val =
      retainedTripleSetPotential hG Z V' J' op' D' Y₁'.val - retainedTripleSetPotential hG Z V' J' op' D' Y₀'.val := by
  have hLZ : ∀ (o : RetainedTripleSetOperators (S := S) hG Z) ν μ x,
      retainedTripleSetLift hG Z o ν μ x ≠ 0 → S.ef x ∈ Z := fun o ν μ x h =>
    space_ne_zero_mem (o.H (piFun hG (retainedTripleSetRows Z) ν)) h
  have hYZ : ∀ Y : retainedTripleFineSpace hG Z, ∀ μ x, Y.val μ x ≠ 0 → S.ef x ∈ Z := fun Y μ x h =>
    space_ne_zero_mem Y h
  rw [pot_split hG V J op D hHb (hLZ op) hsep _ (hYZ Y₁), pot_split hG V J op D hHb (hLZ op) hsep _ (hYZ Y₀),
    pot_split hG V' J' op' D' hHb' (hLZ op') hsep _ (hYZ Y₁'), pot_split hG V' J' op' D' hHb' (hLZ op') hsep _ (hYZ Y₀')]
  -- the rests do not change
  have hR : ∀ (W : Cfg) (J₀ : Forms) (o : RetainedTripleSetOperators (S := S) hG Z)
      (D₀ : Forms → retainedTripleSetRows (S := S) Z → Mat) (X₁ X₀ : Forms), formQ C X₁ = formQ C X₀ →
      rowQ Z C (D₀ X₁) = rowQ Z C (D₀ X₀) →
      rowQ Z C (retainedTripleSetQuadratic Z W X₁ X₁) = rowQ Z C (retainedTripleSetQuadratic Z W X₀ X₀) →
      potR hG Z C W J₀ o D₀ X₁ = potR hG Z C W J₀ o D₀ X₀ := by
    intro W J₀ o D₀ X₁ X₀ h1 h2 h3
    unfold potR
    simp only
    rw [rowQ_sub, rowQ_sub, h1, h2, h3]
  rw [hR V J op D _ _ hQY hDQ hQQ, hR V' J' op' D' _ _ hQY' hDQ' hQQ']
  -- the `C`-parts agree
  have hRowP : ∀ ν : retainedTripleSetRows (S := S) Z → Mat, rowP Z C (rowP Z C ν) = rowP Z C ν := fun ν => by
    funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, h]
  have hC : ∀ (X X' : retainedTripleFineSpace hG Z), formP C X.val = formP C X'.val →
      rowP Z C (D X.val) = rowP Z C (D' X'.val) →
      rowP Z C (retainedTripleSetQuadratic Z V X.val X.val) = rowP Z C (retainedTripleSetQuadratic Z V' X'.val X'.val) →
      potC hG Z C V J op D X.val = potC hG Z C V' J' op' D' X'.val := by
    intro X X' h1 h2 h3
    set L := retainedTripleSetLift hG Z op
    set L' := retainedTripleSetLift hG Z op'
    set ν := D X.val
    have hB : L' (rowP Z C (D' X'.val)) = L (rowP Z C ν) := by rw [← h2, hLC]
    have hB3 : L' (rowP Z C (D' X'.val - retainedTripleSetQuadratic Z V' X'.val X'.val)) =
        L (rowP Z C (ν - retainedTripleSetQuadratic Z V X.val X.val)) := by
      rw [rowP_sub, rowP_sub, ← h2, ← h3, ← rowP_sub, hLC]
    have hBsupp : ∀ ρ μ x, L (rowP Z C ρ) μ x ≠ 0 → S.ef x ∈ Z ∧ S.ef x ∈ C := fun ρ μ x h => by
      rw [← hHb] at h
      by_cases hx : S.ef x ∈ C
      · simp only [formP, hx, ite_true] at h; exact ⟨hLZ op ρ μ x h, hx⟩
      · simp [formP, hx] at h
    have hXsupp : ∀ μ x, formP C X.val μ x ≠ 0 → S.ef x ∈ Z ∧ S.ef x ∈ C := fun μ x h => by
      by_cases hx : S.ef x ∈ C
      · simp only [formP, hx, ite_true] at h; exact ⟨hYZ X μ x h, hx⟩
      · simp [formP, hx] at h
    have hmem : formP C X.val - L (rowP Z C ν) ∈ retainedTripleFineSpace hG (Z ∩ C) := by
      have h1m := formP_mem_inter hG hZC X.property
      have hLm : L (rowP Z C ν) ∈ retainedTripleFineSpace hG (Z ∩ C) := by
        have e : L (rowP Z C ν) = formP C (L (rowP Z C ν)) := by rw [hHb, hRowP]
        rw [e]
        exact formP_mem_inter hG hZC (op.H (piFun hG (retainedTripleSetRows Z) (rowP Z C ν))).property
      exact Submodule.sub_mem _ h1m hLm
    unfold potC
    simp only
    rw [hB, hB3, ← h1, hV0 _ hmem, hHess _ _ hXsupp, hHess _ _ (hBsupp ν), hJC]
  rw [hC Y₁ Y₁' hP1 hDP1 hQP1, hC Y₀ Y₀' hP0 hDP0 hQP0]
  ring

end WalkFamilies
end CoreLean
