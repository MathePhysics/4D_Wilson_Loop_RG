module

public import CoreLean.ZoneSumIso
public import CoreLean.PolarisationCoefficients
public import CoreLean.NearDerivIIIComplex
public import CoreLean.RegularTermsMono

@[expose] public section

/-! # `prop:polarisation`(ii): the polarisation is invariant under the isometries

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): "Differentiating at `B = sB₁ + tB₂` gives
`Π(rB₁, rB₂) = Π(B₁, B₂)` for unit fields with values in `𝔤`, and therefore `Π(rb, rb') = Π(b, b')`, with the extension
to the negative bonds."

For an isometry `r` (a signed permutation `P` and a point `t` of `T^{(j)}`) the transport of the data,
`(RB)(rc) = ε_cB(c)` with `ε_c = −1` if `P` reflects the direction of `c` and `1` otherwise, is a continuous linear
equivalence of the data with values in `𝔤^c` (`isoData`) which does not change the norm (`norm_isoData_le`).
* `Φ(RB) = Φ(B)` for real `B` near `0`: the sum over the sites of `T^{(j)}` is the sum over the points of `T^{(j)}`
  (`sum_levelPoint`), and `zone_sum_iso`; by `lem:real-points`(i) (`real_points_lieC`) for all `B` near `0`, `Φ` being
  holomorphic there (`polarisation_ward_data`); so `D²Φ(0)[RB₁, RB₂] = D²Φ(0)[B₁, B₂]` (`polForm_iso`).
* For the coefficients, `Π(rc, rc') = ε_cε_{c'}Π(c, c')`, by the uniqueness of the coefficients (`coeff_iso`): this is
  `Π(rb, rb') = Π(b, b')` with `Π(b^{−1}, b') = −Π(b, b')`.
* `sum_levelPoint`, `lbSign`, `isoData`, `isoData_lbImg`, `norm_isoData_le`, `polForm_iso`, `coeff_iso`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The sum over the sites of the level `j` is the sum over the points of `T^{(j)}`.** -/
theorem sum_levelPoint (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (f : Tor (ellT S.L S.mT) → ℂ) :
    ∑ y : Site (nn (hS S) S.mT S.k j), f (levelPoint S j y) =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), f z := by
  have hR : S.TL j = range (levelPoint S j) := by
    ext z
    refine ⟨fun hz => ⟨crd S j z, levelPoint_crd S hj hz⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact levelPoint_mem_lattice S hj y
  rw [hR, finsum_mem_range (CoreLean.RetainedUnit.levelPoint_injective S hj), finsum_eq_sum_of_fintype]

/-- The sign `ε_c` of a bond of the layers under the signed permutation `P`. -/
def lbSign (P : SignedPerm) (T : SeqDom) (c : LBond T) : ℂ := if P.neg c.val.2.2 then -1 else 1

omit [NeZero N] in
lemma lbSign_mul_self (P : SignedPerm) (T : SeqDom) (c : LBond T) : lbSign P T c * lbSign P T c = 1 := by
  unfold lbSign; split_ifs <;> norm_num

omit [NeZero N] in
lemma norm_lbSign (P : SignedPerm) (T : SeqDom) (c : LBond T) : ‖lbSign P T c‖ = 1 := by
  unfold lbSign; split_ifs <;> simp

variable {hG : G.LieInput}

/-- **The transport `R` of the data**, `(RB)(rc) = ε_cB(c)`. -/
def isoData (P : SignedPerm) (T : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 T)} (hd : P.IsoData T J t) :
    (LBond T → G.lieCSubmodule hG) ≃L[ℂ] (LBond T → G.lieCSubmodule hG) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun B c' => lbSign P T ((P.lbEquiv T hd).symm c') • B ((P.lbEquiv T hd).symm c')
      invFun := fun B c => lbSign P T c • B (P.lbEquiv T hd c)
      map_add' := fun B B' => funext fun c' => by simp only [Pi.add_apply, smul_add]
      map_smul' := fun a B => funext fun c' => by simp only [Pi.smul_apply, RingHom.id_apply, smul_comm a]
      left_inv := fun B => funext fun c => by
        simp only [Equiv.symm_apply_apply, smul_smul, lbSign_mul_self, one_smul]
      right_inv := fun B => funext fun c' => by
        simp only [Equiv.apply_symm_apply, smul_smul, lbSign_mul_self, one_smul] }

omit [NeZero N] in
lemma isoData_lbImg (P : SignedPerm) (T : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 T)} (hd : P.IsoData T J t)
    (B : LBond T → G.lieCSubmodule hG) (c : LBond T) :
    isoData P T hd B (P.lbImg T hd c) = lbSign P T c • B c := by
  show lbSign P T ((P.lbEquiv T hd).symm (P.lbEquiv T hd c)) • B ((P.lbEquiv T hd).symm (P.lbEquiv T hd c)) = _
  rw [Equiv.symm_apply_apply]

omit [NeZero N] in
lemma norm_isoData_le (P : SignedPerm) (T : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 T)} (hd : P.IsoData T J t)
    (B : LBond T → G.lieCSubmodule hG) : ‖isoData P T hd B‖ ≤ ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c' => ?_
  show ‖lbSign P T ((P.lbEquiv T hd).symm c') • B ((P.lbEquiv T hd).symm c')‖ ≤ ‖B‖
  rw [norm_smul, norm_lbSign, one_mul]
  exact norm_le_pi_norm B _

/-- **`Π(RB₁, RB₂) = Π(B₁, B₂)`** for every isometry of the torus which preserves `T^{(j)}`. -/
theorem polForm_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ →
    ∀ (F : RegularTerms Q j α₀ α₁ E₀ κ) (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      polForm S c F.E (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B₁) (isoData P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) B₂) =
        polForm S c F.E B₁ B₂ := by
  classical
  obtain ⟨a₆s, ha₆s, hSI⟩ := zone_sum_iso G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆w, c₂₀w, ha₆w, hc₂₀w, hWD⟩ := polarisation_ward_data G hG hGc hconn R₀ P₀ hP₀
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ F P t ht B₁ B₂
  set R := isoData (hG := hG) P (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) with hRd
  have hα₀' : 0 < min α₀ (min a₆s a₆w) := lt_min hα₀ (lt_min ha₆s ha₆w)
  have hα₁' : 0 < min α₁ (min a₆s a₆w) := lt_min hα₁ (lt_min ha₆s ha₆w)
  let F' := F.mono (min_le_left α₀ (min a₆s a₆w)) (min_le_left α₁ (min a₆s a₆w))
  have hE : F'.E = F.E := rfl
  obtain ⟨ε, hε, hiso⟩ := hSI S Q hSL hSame hϱ hM hβd hj1 hj c hα₀' hα₁'
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)) F'
  obtain ⟨hAn, -⟩ := hWD S Q hSL hSame hϱ hM hβd hj1 hj c hα₀' hα₁'
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)) F'
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min ε (2 * c₂₀w * min (min α₀ (min a₆s a₆w)) (min α₁ (min a₆s a₆w))) :=
    ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hε (by positivity)
  have hρε : ρ ≤ ε := by rw [hρd]; exact min_le_left _ _
  have hρw : ρ ≤ 2 * c₂₀w * min (min α₀ (min a₆s a₆w)) (min α₁ (min a₆s a₆w)) := by rw [hρd]; exact min_le_right _ _
  -- `Φ` is holomorphic on the ball of radius `ρ`
  have hdiff : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ρ → DifferentiableAt ℂ (polPhi S c F.E) B := by
    intro B hB
    rw [← hE, polPhi_eq_sum]
    have h : ∀ y ∈ (Finset.univ : Finset (Site (nn (hS S) S.mT S.k j))),
        DifferentiableAt ℂ (fun B' => ∑ X ∈ polDomains S hj (levelPoint S j y), nearTerm c F'.E X (levelPoint S j y) B')
          B := fun y _ => by
      have h' : ∀ X ∈ polDomains S hj (levelPoint S j y),
          DifferentiableAt ℂ (nearTerm c F'.E X (levelPoint S j y)) B := fun X hX =>
        (hAn y X hX B (hB.trans_le hρw)).differentiableAt
      exact DifferentiableAt.fun_sum h'
    exact DifferentiableAt.fun_sum h
  -- `Φ(RB) = Φ(B)` on the ball
  have hball : ∀ Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ρ, polPhi S c F.E (R Z) - polPhi S c F.E Z = 0 := by
    refine real_points_lieC G hGc hG (W := ℂ) (F := fun Z => polPhi S c F.E (R Z) - polPhi S c F.E Z)
      isOpen_ball (convex_ball _ _)
      (V := {Z | Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ρ ∧ ∀ cb, (Z cb : Mat) ∈ G.lie})
      (fun Z hZ => hZ.1) (fun Z hZ => hZ.2) ?_ ⟨0, mem_ball_self hρ, fun _ => G.zero_mem_lie⟩ ?_ ?_
    · intro Z₀ hZ₀
      have h0 := mem_ball_zero_iff.1 hZ₀.1
      refine ⟨ρ - ‖Z₀‖, by linarith only [h0], fun Z hZr hZn => ⟨?_, hZr⟩⟩
      rw [mem_ball_zero_iff]
      have := norm_le_insert' Z Z₀
      linarith only [this, hZn]
    · intro Z hZ
      rw [mem_ball_zero_iff] at hZ
      have hRZ : ‖R Z‖ < ρ := (norm_isoData_le _ _ _ Z).trans_lt hZ
      exact ((hdiff (R Z) hRZ).comp Z R.differentiableAt).sub (hdiff Z hZ) |>.differentiableWithinAt
    · rintro Z ⟨hZ, hZr⟩
      rw [mem_ball_zero_iff] at hZ
      have hRZr : ∀ cb, (R Z cb : Mat) ∈ G.lie := fun cb' => by
        obtain ⟨cb, rfl⟩ := (P.lbEquiv (zoneT S Q univ j hj) (zone_isoData S Q hj P ht)).surjective cb'
        rw [P.lbEquiv_apply, hRd, isoData_lbImg]
        unfold lbSign
        split_ifs
        · simp only [neg_smul, one_smul, Submodule.coe_neg]; exact G.neg_mem_lie (hZr cb)
        · simp only [one_smul]; exact hZr cb
      have h := hiso P ht Z (R Z) hZr hRZr (hZ.trans_le hρε)
        (((norm_isoData_le _ _ _ Z).trans_lt hZ).trans_le hρε) (fun y κ => by
          rw [hRd, isoData_lbImg]
          show ((lbSign P (zoneT S Q univ j hj) (zoneBond S Q hj y κ) • Z (zoneBond S Q hj y κ) : G.lieCSubmodule hG) : Mat) = _
          unfold lbSign
          show (((if P.neg κ then (-1 : ℂ) else 1) • Z (zoneBond S Q hj y κ) : G.lieCSubmodule hG) : Mat) = _
          split_ifs
          · simp only [neg_smul, one_smul, Submodule.coe_neg]
          · simp only [one_smul])
      rw [sub_eq_zero]
      unfold polPhi
      rw [sum_levelPoint S hj, sum_levelPoint S hj]
      exact h
  have hev : (polPhi S c F.E ∘ R) =ᶠ[𝓝 0] polPhi S c F.E := by
    filter_upwards [ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) hρ] with Z hZ
    exact sub_eq_zero.1 (hball Z hZ)
  have hcomp : iteratedFDeriv ℂ 2 ((polPhi S c F.E) ∘ R) 0 =
      (iteratedFDeriv ℂ 2 (polPhi S c F.E) (R 0)).compContinuousLinearMap fun _ => (R : _ →L[ℂ] _) := by
    simp only [← iteratedFDerivWithin_univ]
    have h := R.iteratedFDerivWithin_comp_right (polPhi S c F.E) uniqueDiffOn_univ (mem_univ (R 0)) 2
    rwa [preimage_univ] at h
  have hR0 : R 0 = 0 := map_zero R
  unfold polForm
  have e1 := congrArg (fun f => f ![B₁, B₂]) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hR0] at e1
  have hv : (fun i => (R : _ →L[ℂ] _) (![B₁, B₂] i)) = ![R B₁, R B₂] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at e1
  rw [← e1, (hev.iteratedFDeriv ℂ 2).eq_of_nhds]

omit [NeZero N] in
/-- **The coefficients under an isometry**: `Π(rc, rc') = ε_cε_{c'}Π(c, c')`, from the expansion, its uniqueness, and
`Π(RB₁, RB₂) = Π(B₁, B₂)`. -/
theorem coeff_iso {T : SeqDom} (Pol : (LBond T → G.lieCSubmodule hG) → (LBond T → G.lieCSubmodule hG) → ℂ)
    (Pc : LBond T → LBond T → ℂ)
    (hexp : ∀ B₁ B₂, Pol B₁ B₂ = ∑ b, ∑ b', Pc b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (huniq : ∀ P' : LBond T → LBond T → ℂ,
      (∀ B₁ B₂, Pol B₁ B₂ = ∑ b, ∑ b', P' b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) → P' = Pc)
    (P : SignedPerm) {J : ℕ} {t : Site (SequenceAverages.N0 T)} (hd : P.IsoData T J t)
    (hiso : ∀ B₁ B₂, Pol (isoData P T hd B₁) (isoData P T hd B₂) = Pol B₁ B₂) (c c' : LBond T) :
    Pc (P.lbImg T hd c) (P.lbImg T hd c') = lbSign P T c * lbSign P T c' * Pc c c' := by
  classical
  set e := P.lbEquiv T hd
  have hP' : (fun c c' => lbSign P T c * lbSign P T c' * Pc (e c) (e c')) = Pc := by
    refine huniq _ fun B₁ B₂ => ?_
    rw [← hiso, hexp]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have h1 : isoData P T hd B₁ (e c) = lbSign P T c • B₁ c := isoData_lbImg P T hd B₁ c
    have h2 : isoData P T hd B₂ (e c') = lbSign P T c' • B₂ c' := isoData_lbImg P T hd B₂ c'
    rw [h1, h2, Submodule.coe_smul, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h := congrFun (congrFun hP' c) c'
  calc Pc (P.lbImg T hd c) (P.lbImg T hd c') = Pc (e c) (e c') := rfl
    _ = (lbSign P T c * lbSign P T c) * (lbSign P T c' * lbSign P T c') * Pc (e c) (e c') := by
        rw [lbSign_mul_self, lbSign_mul_self, one_mul, one_mul]
    _ = lbSign P T c * lbSign P T c' * (lbSign P T c * lbSign P T c' * Pc (e c) (e c')) := by ring
    _ = lbSign P T c * lbSign P T c' * Pc c c' := by rw [h]

end RetainedSmallField
end CoreLean

end
