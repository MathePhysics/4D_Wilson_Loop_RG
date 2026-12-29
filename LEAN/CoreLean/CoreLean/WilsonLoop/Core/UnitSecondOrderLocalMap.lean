module

public import CoreLean.WilsonLoop.Core.UnitLocalOperators
public import CoreLean.WilsonLoop.Core.UnitSecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The second-order part of the unit average through local maps

The second-order part `h C̃^{(2)}(B, B')` of the average of a step (Core `def:unit-average`(i),
(ii), `eq:unit-form`) at a configuration `V` is a bilinear map of the forms `B`, `B'` on the box
of a bond, one function on all the tori of at least two blocks per side.  With `B` carried by one
bond of the box, with one value, it is a local map of `B'` (`LocalBlockMap.secondOrderSlot`), and
`h C̃^{(2)}(B, B')` is the sum over the bonds of the box and over an orthonormal basis of `𝔤` of the
coordinates of `B` times these maps (`inner_unitSecondOrderL2`).  So the general facts on local maps
hold for the pairing of `h C̃^{(2)}` with a field (Supplement `S-prop:current-terms`(d)).

## Main definitions

* `LocalBlockMap.secondOrderSlot`: the local map `B' ↦ (L q_c)⁻¹ C̃^{(2)}(B, B')(c)`, `B` with the
  value `Z` at one bond of the box.

## Main statements

* `unitC2Bilin_apply_eq_boxTransport`: `C̃^{(2)}` on two tori of at least two blocks per side.
* `inner_unitSecondOrderL2`: **`h C̃^{(2)}` in the pairings**.
* `LocalBlockMap.secondOrderSlot_eq_of_avgLoopsLtAt`: the map does not depend on the radius.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-average`(i), (ii), `prop:relative-average`(viii),
  `lem:unit-average-bond`(i), `eq:unit-form`.
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms`(d).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LatticePaths RelativeAverage AxialReference

local notation "Mat[" N "]" => Matrix (Fin N) (Fin N) ℂ

/-! ### The second derivative of a function of the data on a box -/

section Transport

variable {N h n n' n'' : ℕ} [NeZero n] [NeZero n'] [NeZero n''] {y : Site n} {y' : Site n'}
  {y'' : Site n''}

omit [NeZero n''] in
/-- The transports of the forms between the boxes compose. -/
theorem boxTransport_boxTransport (hn' : 4 * h + 2 ≤ n') (B : Form1 N n) :
    boxTransport h y' y'' (boxTransport h y y' B) = boxTransport h y y'' B := by
  funext ν z
  change (if InR h (rep y'' h z) then _ else _) = if InR h (rep y'' h z) then _ else _
  exact if_ctx_congr Iff.rfl (fun hz ↦ boxTransport_apply_ofs hn' B hz ν) fun _ ↦ rfl

/-- **A function of the data on a box has its second derivative read through the transport** (Core
`prop:relative-average`(viii), "One function for all scales"), as for the first derivative
(`fderiv_eq_comp_boxTransport_of_agree`), with no differentiability. -/
theorem fderiv_fderiv_eq_boxTransport_of_agree {V : Config N n} {V' : Config N n'} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hn : 4 * h + 2 ≤ n) (hn' : 4 * h + 2 ≤ n')
    (hV : ∀ v, InR h v → ∀ ν, V ν (ofs y v) = V' ν (ofs y' v)) {f : Form1 N n → E}
    {f' : Form1 N n' → E} (hf : ∀ C C', Agree h V C y V' C' y' → f C = f' C') (B B' : Form1 N n) :
    fderiv ℂ (fderiv ℂ f) 0 B B' =
      fderiv ℂ (fderiv ℂ f') 0 (boxTransport h y y' B) (boxTransport h y y' B') :=
  GridMaps.fderiv2_of_comp_idem f' f (boxTransport h y y') (boxTransport h y' y)
    (fun C ↦ hf _ _ (agree_boxTransport hn' hV C))
    (fun C' ↦ (hf _ _ (agree_boxTransport hn (fun v hv ν ↦ (hV v hv ν).symm) C').symm).symm)
    (fun C ↦ by rw [boxTransport_boxTransport hn, boxTransport_boxTransport hn'])
    (fun C' ↦ by rw [boxTransport_boxTransport hn', boxTransport_boxTransport hn]) B B'

/-- **The transport of a form to its own box is the sum of its values at the bonds of the box**,
whose points are those of the torus of side `4h + 2` or more. -/
theorem boxTransport_self_eq_sum {k : ℕ} [NeZero k] (hk : k = 4 * h + 2) (hn : 4 * h + 2 ≤ n)
    (B : Form1 N n) : boxTransport h y y B = ∑ s : Fin 4 × Site k,
      Form1.single (s.1, ofs y (rep 0 h s.2)) (B s.1 (ofs y (rep 0 h s.2))) := by
  subst hk
  have hR (z : Site (4 * h + 2)) : InR h (rep 0 h z) := fun σ ↦ by
    have := rep_range 0 h z σ
    constructor <;> push_cast at this ⊢ <;> omega
  rw [← boxTransport_boxTransport (y' := (0 : Site (4 * h + 2))) le_rfl]
  have hB : boxTransport h y (0 : Site (4 * h + 2)) B = ∑ s : Fin 4 × Site (4 * h + 2),
      Form1.single (s.1, ofs 0 (rep 0 h s.2)) (B s.1 (ofs y (rep 0 h s.2))) := by
    funext ν z
    simp only [Finset.sum_apply, Form1.single_apply, StraightExtension.ofs_rep]
    rw [Finset.sum_eq_single (ν, z) (fun s _ hs ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hs)
      (by simp), ite_eq_left rfl, boxTransport_apply, ite_eq_left_of_eq_true _ _ (eq_true (hR z))]
  rw [hB, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ boxTransport_single le_rfl hn (hR _) _ _

end Transport

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {L m m' : ℕ} [NeZero (L * m)]
  [NeZero (L * m')] {r r' : ℝ}

/-- **`C̃^{(2)}` is one function on all the tori of at least two blocks per side** (Core
`def:unit-average`(i), `prop:relative-average`(viii)), read through the transport of the forms. -/
theorem unitC2Bilin_apply_eq_boxTransport (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {V : Config N (L * m)} {V' : Config N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'}
    (hV : ∀ v, InR (L / 2) v → ∀ ν,
      V ν (ofs (scaleSite L y) v) = V' ν (ofs (scaleSite L y') v)) (B B' : Form1 N (L * m)) :
    unitC2Bilin r L V B B' μ y = unitC2Bilin r L V'
      (boxTransport (L / 2) (scaleSite L y) (scaleSite L y') B)
        (boxTransport (L / 2) (scaleSite L y) (scaleSite L y') B') μ y' := by
  rw [unitC2Bilin_apply, unitC2Bilin_apply]
  exact congrArg _ (fderiv_fderiv_eq_boxTransport_of_agree
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm)
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm') hV
    (fun C C' h ↦ unitC_apply_eq_of_agree hL hm hm' μ h) B B')

/-! ### The local maps -/

variable [NeZero N]

/-- **The second-order part with one argument carried by one bond** (Core `def:unit-average`(i),
(ii)), at the radius `0 < r ≤ 1` of the logarithms: `B' ↦ (L q_c(V))⁻¹ C̃^{(2)}(B, B')(c)`, where
`B` has the value `Z` at the bond `(ν, L c₋ + v)` of the box and is `0` elsewhere. -/
def LocalBlockMap.secondOrderSlot (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hL : Odd L) (ν : Fin 4) {v : Fin 4 → ℤ} (hv : InR (L / 2) v) (Z : Mat[N]) :
    LocalBlockMap N L where
  toFun V c := (Ring.inverse ((L : ℂ) • unitQc r L V c)).toLinearMap ∘ₗ LinearMap.proj c.2 ∘ₗ
    LinearMap.proj c.1 ∘ₗ unitC2Bilin r L V (Form1.single (ν, ofs (scaleSite L c.2) v) Z)
  apply_eq_of_forall_inR {m m' _ _} hm hm' V V' μ y y' hV B := by
    change Ring.inverse ((L : ℂ) • unitQc r L V (μ, y)) (unitC2Bilin r L V _ B μ y) =
      Ring.inverse ((L : ℂ) • unitQc r L V' (μ, y')) (unitC2Bilin r L V' _ _ μ y')
    rw [unitQc_eq_of_forall_inR hL hm hm' (c := (μ, y)) (c' := (μ, y')) rfl hV,
      unitC2Bilin_apply_eq_boxTransport hL hm hm' μ hV,
      boxTransport_single ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm)
        ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm') hv]
  analyticAt_apply {m _} hm V p₀ hV h1 c B := by
    have : NeZero m := ⟨by omega⟩
    have hg (μ : Fin 4) (y : Site m) : (V p₀).AvgLoopsLtAt r L μ y := by
      rw [h1]; exact Config.avgLoopsLtAt_one hr
    obtain ⟨u, hu⟩ := isUnit_smul_unitQc_one (N := N) hL hm hr c
    have hi := analyticAt_inverse (𝕜 := ℂ) u
    rw [hu, ← h1] at hi
    exact (hi.comp_of_eq (analyticAt_smul_unitQc_comp hL hr₁ hV (hg _ _)) rfl).clm_apply
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_unitC2Bilin_comp hL hr₁ hV hg
        analyticAt_const analyticAt_const) c.1) c.2)

theorem LocalBlockMap.secondOrderSlot_apply (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L) (ν : Fin 4)
    {v : Fin 4 → ℤ} (hv : InR (L / 2) v) (Z : Mat[N]) (V : Config N (L * m)) (c : Fin 4 × Site m)
    (B : Form1 N (L * m)) : (secondOrderSlot N hr hr₁ hL ν hv Z).toFun V c B =
      Ring.inverse ((L : ℂ) • unitQc r L V c)
        (unitC2Bilin r L V (Form1.single (ν, ofs (scaleSite L c.2) v) Z) B c.1 c.2) :=
  rfl

/-- **The map does not depend on the radius of the logarithms** where the loops of the bond lie in
both balls (`unitC2Bilin_apply_eq_Ct2bil`). -/
theorem LocalBlockMap.secondOrderSlot_eq_of_avgLoopsLtAt (hr : 0 < r) (hr₁ : r ≤ 1) (hr' : 0 < r')
    (hr₁' : r' ≤ 1) (hL : Odd L) (ν : Fin 4) {v : Fin 4 → ℤ} (hv : InR (L / 2) v) (Z : Mat[N])
    {V : Config N (L * m)} {c : Fin 4 × Site m} (hV : V.AvgLoopsLtAt r L c.1 c.2)
    (hV' : V.AvgLoopsLtAt r' L c.1 c.2) :
    (secondOrderSlot N hr hr₁ hL ν hv Z).toFun V c =
      (secondOrderSlot N hr' hr₁' hL ν hv Z).toFun V c :=
  LinearMap.ext fun B ↦ by
    rw [secondOrderSlot_apply, secondOrderSlot_apply, unitQc_eq_of_avgLoopsLtAt hL hV hV',
      unitC2Bilin_apply_eq_Ct2bil hL hV, unitC2Bilin_apply_eq_Ct2bil hL hV']

/-! ### The pairing with a field -/

/-- **The second-order part `h C̃^{(2)}` in the pairings** (Core `def:unit-average`(i), (ii),
`eq:unit-form`): the sum over the bonds `(ν, x)` of the box of a bond `c` and over an orthonormal
basis `e` of `𝔤` of the coordinates of the first form at the bond times the local maps of the second
form (`LocalBlockMap.secondOrderSlot`), paired with the field at the central bonds. -/
theorem inner_unitSecondOrderL2 [NeZero L] [NeZero m] (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L)
    (hm : 2 ≤ m) (V : Config N (L * m)) (f g w : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪unitSecondOrderL2 r L V hG f g, w⟫ = ∑ c : Fin 4 × Site m,
      ∑ i : (Fin 4 × Site (L * 2)) × Fin (Module.finrank ℝ (LieSpace hG)),
        ⟪stdOrthonormalBasis ℝ (LieSpace hG) i.2,
            f.ofLp (i.1.1, ofs (scaleSite L c.2) (rep 0 (L / 2) i.1.2))⟫ *
          ⟪((LocalBlockMap.secondOrderSlot N hr hr₁ hL i.1.1 (LocalBlockMap.inR_rep hL i.1.2)
            (LieSpace.val (stdOrthonormalBasis ℝ (LieSpace hG) i.2))).bondMap hG V g).ofLp c,
              w.ofLp (unitCentralBond L c)⟫ := by
  set e := stdOrthonormalBasis ℝ (LieSpace hG)
  have hn := (Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm
  rw [unitSecondOrderL2_apply, inner_projForm1L2_unitH]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hf : unitC2Bilin r L V (LieSpace.valForm1L2 hG _ f) (LieSpace.valForm1L2 hG _ g) c.1 c.2 =
      ∑ i : (Fin 4 × Site (L * 2)) × Fin (Module.finrank ℝ (LieSpace hG)),
        ⟪e i.2, f.ofLp (i.1.1, ofs (scaleSite L c.2) (rep 0 (L / 2) i.1.2))⟫ •
          unitC2Bilin r L V (Form1.single (i.1.1, ofs (scaleSite L c.2) (rep 0 (L / 2) i.1.2))
            (LieSpace.val (e i.2))) (LieSpace.valForm1L2 hG _ g) c.1 c.2 := by
    have h (A : Form1 N (L * m)) : unitC2Bilin r L V A (LieSpace.valForm1L2 hG _ g) c.1 c.2 =
        unitC2Bilin r L V (boxTransport (L / 2) (scaleSite L c.2) (scaleSite L c.2) A)
          (LieSpace.valForm1L2 hG _ g) c.1 c.2 := by
      have h₁ (A : Form1 N (L * m)) := unitC2Bilin_apply_eq_boxTransport (r := r) hL hm hm
        (V := V) (V' := V) c.1 (y := c.2) (y' := c.2) (fun _ _ _ ↦ rfl) A
          (LieSpace.valForm1L2 hG _ g)
      exact (h₁ A).trans (((h₁ _).trans (by rw [boxTransport_boxTransport hn])).symm)
    have hk : L * 2 = 4 * (L / 2) + 2 := by have := Nat.odd_iff.1 hL; omega
    rw [h, boxTransport_self_eq_sum hk hn, Fintype.sum_prod_type (α₁ := Fin 4 × Site (L * 2)),
      map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    set b : Fin 4 × Site (L * m) := (s.1, ofs (scaleSite L c.2) (rep 0 (L / 2) s.2))
    have hs : Form1.single b (LieSpace.valForm1L2 hG _ f b.1 b.2) =
        ∑ a, ⟪e a, f.ofLp b⟫ • Form1.single b (LieSpace.val (e a)) := by
      have hv : LieSpace.valForm1L2 hG _ f b.1 b.2 =
          ∑ a, ⟪e a, f.ofLp b⟫ • LieSpace.val (e a) := by
        simp only [← map_smul, ← map_sum, e.sum_repr']
        rfl
      rw [hv]
      funext σ z
      simp only [Finset.sum_apply, Pi.smul_apply, Form1.single_apply]
      split_ifs <;> simp
    change (unitC2Bilin r L V (Form1.single b (LieSpace.valForm1L2 hG _ f b.1 b.2))
      (LieSpace.valForm1L2 hG _ g)) c.1 c.2 = _
    rw [hs]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.map_smul_of_tower]
    rfl
  rw [hf, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LocalBlockMap.bondMap_apply, LocalBlockMap.secondOrderSlot_apply,
    ContinuousLinearMap.map_smul_of_tower, map_smul, real_inner_smul_left]

end CoreLean.WilsonLoop
