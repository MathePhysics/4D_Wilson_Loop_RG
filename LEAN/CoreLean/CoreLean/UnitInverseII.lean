module

public import CoreLean.UnitInverseI

@[expose] public section

/-! # `lem:unit-inverse-walks`(ii): the operators `F'_□` and `Γ^U_□` as functions of the pair

BALABAN_CORE.tex, l. 10765: "`Γ^U_□` is local, holomorphic and covariant, as `F^U_□` is".

* `qGam'_U`, `qGam'_localDomains`: `𝔔'_Γ` depends on the configuration only and is a family of local domains (at
  `(□, R_W)`, `□ ∈ 𝒟_n`, it is `QSmall c'_Γ (R_W + 9) □`: `qSmall_local`, `qSmall_open`).
* `fsq_split`: `F'_□ = (1_{S_□}Γ_s1_{S_□})π + 1_{S_□}(x + 1 − π)1_{S_□}`, since `π` commutes with `1_{S_□}`;
  `fsq_local`, `fsq_analytic`, `fsq_cov`: `F'_□` with `Γ_s = Σ_{ι ∈ I_□}𝒦_ι` is local on `□̃^{K_Γ}`, holomorphic in the
  `𝔤^c` directions and covariant (`trunc_local`, `trunc_analytic`, `trunc_cov`).
* `ring_inverse_conj`, `gamOf_act`: `gamOf T (Ad_uFAd_{u^{-1}}) = Ad_u gamOf T F Ad_{u^{-1}}`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

omit [NeZero N] in
/-- The membership of `𝔔'_Γ(□, r)` depends on the configuration only. -/
lemma qGam'_U (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ) (RW n : ℕ) (cGam' : ℝ) (q : Cube S hM hR) (r : ℕ)
    (Φ Φ' : Quad S N) (h : Φ.U = Φ'.U) :
    Φ ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r ↔
      Φ' ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r := by
  unfold QGam'
  split_ifs
  · unfold QSmall
    simp only [Set.mem_setOf_eq, h]
  · exact qGam_U ccube cE RX cGam q r Φ Φ' h

omit [NeZero N] in
include hG in
/-- **`𝔔'_Γ` is a family of local domains** if `𝔔_Γ` is and `c'_Γ ≤ 1/256`. -/
theorem qGam'_localDomains {ccube cE cGam cGam' : ℝ} (hc' : cGam' ≤ 1 / 256) (RX RW n : ℕ)
    (h𝔔 : IsLocalDomains G (QGam (hM := hM) (hR := hR) G ccube cE RX cGam)) :
    IsLocalDomains G (QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam') := by
  refine ⟨fun q r Φ Φ' hEq => ?_, fun q r U v hv hmem => ?_⟩
  · unfold QGam'
    split_ifs with h
    · rw [h.1] at hEq
      exact ⟨qSmall_local hEq, qSmall_local' hEq⟩
    · exact h𝔔.1 q r Φ Φ' hEq
  · unfold QGam' at hmem ⊢
    split_ifs with h
    · rw [if_pos h] at hmem
      exact qSmall_open hG hc' (RW + 9) q U hv hmem
    · rw [if_neg h] at hmem
      exact h𝔔.2 q r U v hv hmem

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **`F'_□` split**: `1_T(Γπ + C)1_T = (1_TΓ1_T)π + 1_TC1_T`, `C = x + 1 − π`. -/
lemma fsq_split (T : Set (LBond S)) (Γs : Dat) (x : ℝ) :
    FSqG hG T Γs x = ((restrBonds T).comp (Γs.comp (restrBonds T))).comp (projD hG S) +
      (restrBonds T).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
        (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)).comp (restrBonds T)) := by
  ext1 f
  simp only [FSqG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add, projD_restr]

omit [NeZero N] in
/-- **The inverse of a conjugate** in a monoid with zero. -/
lemma ring_inverse_conj {M : Type*} [MonoidWithZero M] (u : Mˣ) (a : M) :
    Ring.inverse ((u : M) * a * ↑u⁻¹) = u * Ring.inverse a * ↑u⁻¹ := by
  by_cases ha : IsUnit a
  · obtain ⟨a', rfl⟩ := ha
    have e : (u : M) * a' * ↑u⁻¹ = ((u * a' * u⁻¹ : Mˣ) : M) := by simp only [Units.val_mul]
    rw [e, Ring.inverse_unit, Ring.inverse_unit]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  · have hb : ¬ IsUnit ((u : M) * a * ↑u⁻¹) := fun hb => ha (by
      have h1 := (u⁻¹.isUnit.mul hb).mul u.isUnit
      have e : (↑u⁻¹ : M) * ((u : M) * a * ↑u⁻¹) * u = a := by
        simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
      rwa [e] at h1)
    rw [Ring.inverse_non_unit _ hb, Ring.inverse_non_unit _ ha, mul_zero, zero_mul]

/-- **`gamOf` of a conjugate**: `gamOf T (Ad_uFAd_{u^{-1}}) = Ad_u gamOf T F Ad_{u^{-1}}`. -/
lemma gamOf_act (T : Set (LBond S)) (F : Dat) (u : Site (SequenceAverages.N0 S) → GLN) :
    gamOf T ((actL u).comp (F.comp (actL fun x => (u x)⁻¹))) =
      (actL u).comp ((gamOf T F).comp (actL fun x => (u x)⁻¹)) := by
  set w : Site (SequenceAverages.N0 S) → GLN := fun x => (u x)⁻¹ with hw
  have h1 : (actL u).comp (actL w) = ContinuousLinearMap.id ℂ _ := by
    ext1 g
    simp only [ContinuousLinearMap.comp_apply, actL_apply, ContinuousLinearMap.id_apply]
    exact act_act_inv u g
  have h2 : (actL w).comp (actL u) = ContinuousLinearMap.id ℂ _ := by
    ext1 g
    simp only [ContinuousLinearMap.comp_apply, actL_apply, ContinuousLinearMap.id_apply]
    exact act_inv_act u g
  let U : Datˣ := ⟨actL u, actL w, h1, h2⟩
  have hc : compRestr (N := N) T = (actL u).comp ((compRestr T).comp (actL w)) := by
    ext1 g
    simp only [compRestr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, actL_apply, map_sub]
    rw [restr_act, act_act_inv, act_act_inv]
  have hU1 : (U : Dat) = actL u := rfl
  have hU2 : ((U⁻¹ : Datˣ) : Dat) = actL w := rfl
  have hsum : (actL u).comp (F.comp (actL w)) + compRestr T =
      (U : Dat) * (F + compRestr T) * ((U⁻¹ : Datˣ) : Dat) := by
    rw [hU1, hU2, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ← hc]
  show Ring.inverse ((actL u).comp (F.comp (actL w)) + compRestr T) - compRestr T =
    (actL u).comp ((Ring.inverse (F + compRestr T) - compRestr T).comp (actL w))
  rw [hsum, ring_inverse_conj, hU1, hU2, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← hc]

/-- The composition with `π` on the right, as a continuous linear map of operators. -/
def rcompD : Dat →L[ℂ] Dat :=
  (ContinuousLinearMap.compL ℂ (LBond S → Mat) (LBond S → Mat) (LBond S → Mat)).flip (projD hG S)

lemma rcompD_apply (Γ : Dat) : rcompD hG Γ = Γ.comp (projD hG S) := by
  simp only [rcompD, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

section Trunc

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} {I : Type} {ω : I → RWalk hD RW}
  {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

/-- **`F'_□` depends on the pair on `Y` only.** -/
lemma fsq_local (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K)
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (x : ℝ) (Φ Φ' : Quad S N) (h : Φ.EqOn Φ' Y) :
    FSqG hG T (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x = FSqG hG T (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ') x := by
  rw [trunc_local hK _ Y (fun ι h => h) Φ Φ' h]

/-- **`F'_□` is holomorphic** in the `𝔤^c`-valued variables at the pairs admissible on `Y`. -/
theorem fsq_analytic (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (h𝔔 : IsLocalDomains G 𝔔)
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (x : ℝ) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hv : ∀ w, LieCQuad G (v + φ w)) (hΦ : Admissible hD RW 𝔔 Y (Quad.move U v)) :
    AnalyticAt ℂ (fun w => FSqG hG T (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 (Quad.move U (v + φ w))) x) 0 := by
  have h1 := trunc_analytic hRM hδ hK h𝔔 {ι | (ω ι).X ⊆ Y} Y (fun ι h => h) T U v φ hv hΦ
  have h2 : AnalyticAt ℂ (fun w => rcompD hG ((restrBonds T).comp ((∑' ι : {ι | (ω ι).X ⊆ Y},
      K ι.1 (Quad.move U (v + φ w))).comp (restrBonds T)))) 0 := by
    refine AnalyticAt.comp (g := fun Γ => rcompD hG Γ) ?_ h1
    exact ContinuousLinearMap.analyticAt _ _
  refine (h2.add (analyticAt_const (v := (restrBonds T).comp ((((x : ℝ) : ℂ) •
    ContinuousLinearMap.id ℂ (LBond S → Mat) + (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)).comp
      (restrBonds T))))).congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, rcompD_apply]
  exact (fsq_split hG T _ x).symm

/-- **`F'_□` is covariant** at the pairs admissible on `Y` which a gauge transformation maps to such pairs. -/
theorem fsq_cov (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K)
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (x : ℝ) (Φ : Quad S N)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ y, u y ∈ G.complexified)
    (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦu : Admissible hD RW 𝔔 Y (Φ.gauge u)) (f : LBond S → Mat) :
    FSqG hG T (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 (Φ.gauge u)) x ((dataKind S).act u f) =
      (dataKind S).act u (FSqG hG T (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x f) := by
  have hc := trunc_cov hRM hδ hK {ι | (ω ι).X ⊆ Y} Y (fun ι h => h) T Φ u hu hΦ hΦu (projD hG S f)
  rw [fsq_split, fsq_split]
  set C := (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
    (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)) with hCdef
  have hCa : ∀ g, C ((dataKind S).act u g) = (dataKind S).act u (C g) := fun g => by
    rw [hCdef]
    exact shiftC_act hG x u hu g
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  rw [projD_act hG u hu f, hc, restr_act, hCa, restr_act, ← actL_apply, ← actL_apply, ← actL_apply, map_add]

end Trunc

end WalkFamilies
end CoreLean

end
