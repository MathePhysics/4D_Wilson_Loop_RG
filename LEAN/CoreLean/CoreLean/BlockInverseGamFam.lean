import CoreLean.BlockInverseGamOf

/-! # `lem:block-inverse-walks`(ii): the families `h̄_□Γ_□h̄_□` and `Γ_□h̄_□`

BALABAN_CORE.tex, l. 10335. For operators `Γ_□` on the data which vanish off a set `T_□` of retained bonds with the
first ends in `□̃⁰` (on both sides), with the entries `‖Γ_□[c, c']Z‖ ≤ C a_{j(c₋)}^{-2}e^{-θd(c₋, c'₋)}‖Z‖`, local on
`□̃^{R_X+9}`, holomorphic and covariant there, the operators `a_□Γ_□b_□` (`a_□, b_□` multiplications by functions with
values in `[-1, 1]`) with the walk `((□, R_X))` of one cube form a family with the constants `(8C, -2, θ)`
(`gam_family`): the data norm at `y` is the largest norm at the at most eight bonds with the first end `y`
(`retainedKernel_sum_layer_first_end`), and `d_{((□, R_X))}(y, y') ≤ d(y, y')` for `y ∈ □̃^{R_X+9}`. The walks of one
cube with a radius `r` (`first_last_single_r`, `X_single_r`, `dist_single_le_r`) are those of `WalkOneCube` with `r` for
`0`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

omit [NeZero N] in
/-- The first and the last cube of the walk `(□, r)`. -/
lemma first_last_single_r {ω : RWalk hD RW} {q : Cube S hM hR} {r : ℕ} (hω : ω.cubes = [(q, r)]) :
    ω.first = (q, r) ∧ ω.last = (q, r) := by
  constructor
  · unfold RWalk.first; simp only [hω, List.head_cons]
  · unfold RWalk.last; simp only [hω, List.getLast_singleton]

omit [NeZero N] in
/-- `X((□, r)) = □̃^{r+9}`. -/
lemma X_single_r {ω : RWalk hD RW} {q : Cube S hM hR} {r : ℕ} (hω : ω.cubes = [(q, r)]) : ω.X = enl q (r + 9) := by
  unfold RWalk.X
  simp only [hω, List.mem_singleton]
  ext x
  simp

omit [NeZero N] in
/-- **`d_ω(y, y') ≤ d(y, y')` on the walk `(□, r)`** for `y ∈ □̃^{r+9}`. -/
lemma dist_single_le_r {ω : RWalk hD RW} {q : Cube S hM hR} {r : ℕ} (hω : ω.cubes = [(q, r)])
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q (r + 9)) (y' : Site (SequenceAverages.N0 S)) :
    ω.dist y y' ≤ S.dF y y' := by
  obtain ⟨cubes, hne, hmem, hchain⟩ := ω
  simp only at hω
  subst hω
  unfold RWalk.dist
  refine csInf_le ⟨0, fun d hd => ?_⟩ ⟨fun _ => y, fun l => ?_, Nat.one_pos, ?_⟩
  · obtain ⟨z, -, hl, rfl⟩ := hd
    refine add_nonneg (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · have hl : l = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have h : (l : ℕ) < 1 := l.isLt
      show (l : ℕ) = 0; omega)
    subst hl
    exact hy
  · simp [S.dF_self]

omit [NeZero N] in
lemma enl_mono' (q : Cube S hM hR) {m n : ℕ} (h : m ≤ n) : enl q m ⊆ enl q n :=
  tcube_mono S _ _ (by exact_mod_cast h)

lemma entry_zero_of_not_mem {T : Set (LBond S)} {A : Dat} (hA : A.comp (restrBonds T) = A) {c c' : LBond S}
    (hc' : c' ∉ T) (Z : Mat) : entry A c c' Z = 0 := by
  unfold entry
  have h : restrBonds T (Pi.single c' Z) = 0 := by
    funext c''
    rw [restr_apply]
    split_ifs with h
    · have hne : c'' ≠ c' := fun he => hc' (he ▸ h)
      rw [Pi.single_eq_of_ne hne]; rfl
    · rfl
  rw [← hA, ContinuousLinearMap.comp_apply, h, map_zero]
  rfl

lemma apply_zero_of_not_mem {T : Set (LBond S)} {A : Dat} (hA : (restrBonds T).comp A = A) {c : LBond S}
    (hc : c ∉ T) (f : LBond S → Mat) : A f c = 0 := by
  rw [← hA, ContinuousLinearMap.comp_apply, restr_apply, if_neg hc]

lemma norm_hMul_le {a : LBond S → ℝ} (ha : ∀ c, |a c| ≤ 1) (f : LBond S → Mat) (c : LBond S) :
    ‖hMul a f c‖ ≤ ‖f c‖ := by
  rw [hMul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha c)

/-- **The families of `lem:block-inverse-walks`(ii)**: `a_□Γ_□b_□` with the walks `((□, R_X))`. -/
theorem gam_family (G : GaugeGroup N) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {RX : ℕ}
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (T : Cube S hM hR → Set (LBond S))
    (hTR : ∀ q, T q ⊆ retainedLayerBonds S ΩD) (hT0 : ∀ q c, c ∈ T q → cm c ∈ enl q 0)
    (Γ : Cube S hM hR → Quad S N → Dat) {Cent θ : ℝ} (hCent : 0 ≤ Cent) (hθ : 0 ≤ θ)
    (hΓr : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      (Γ q Φ).comp (restrBonds (T q)) = Γ q Φ)
    (hΓl : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      (restrBonds (T q)).comp (Γ q Φ) = Γ q Φ)
    (hent : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      ∀ c c' Z, c ∈ T q → c' ∈ T q → ‖entry (Γ q Φ) c c' Z‖ ≤
        Cent * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hloc : ∀ q Φ Φ', Φ.EqOn Φ' (enl q (RX + 9)) → Γ q Φ = Γ q Φ')
    (hholo : ∀ q (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (toDomainsDirichlet S hM hR hD).InD q → (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW 𝔔 (enl q (RX + 9)) (Quad.move U v) →
      AnalyticAt ℂ (fun w => Γ q (Quad.move U (v + φ w))) 0)
    (hcov : ∀ q Φ (u : Site (SequenceAverages.N0 S) → GLN), (toDomainsDirichlet S hM hR hD).InD q →
      (∀ x, u x ∈ G.complexified) → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      Admissible hD RW 𝔔 (enl q (RX + 9)) (Φ.gauge u) → ∀ f,
        Γ q (Φ.gauge u) ((dataKind S).act u f) = (dataKind S).act u (Γ q Φ f))
    (a b : Cube S hM hR → LBond S → ℝ) (ha : ∀ q c, |a q c| ≤ 1) (hb : ∀ q c, |b q c| ≤ 1)
    (ω₁ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, RX)]) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θ ω₁ (fun _ => 8 * Cent)
      (fun q Φ => (hMul (a q.1)).comp ((Γ q.1 Φ).comp (hMul (b q.1)))) := by
  have hfl := fun q => first_last_single_r (hω₁ q)
  have hX := fun q => X_single_r (hω₁ q)
  have h8 : (0 : ℝ) ≤ 8 * Cent := by positivity
  have h04 : ∀ q : Cube S hM hR, enl q 0 ⊆ enl q (RX + 4) := fun q => enl_mono' q (by omega)
  have h09 : ∀ q : Cube S hM hR, enl q 0 ⊆ enl q (RX + 9) := fun q => enl_mono' q (by omega)
  refine ⟨fun _ => h8, fun q Φ hΦ f => ?_, fun q Φ hΦ f y hy => ?_, fun q Φ hΦ f y hy => ?_,
    fun q Φ Φ' h => ?_, fun q U v W _ _ φ hv hΦ => ?_, fun q Φ u hu hΦ hΦu f => ?_, ?_⟩
  · -- (W1) the input is read on `□̃^{R_X+4}`
    rw [hX q] at hΦ
    rw [(hfl q).2]
    simp only [ContinuousLinearMap.comp_apply]
    have e : restrBonds (T q.1) (hMul (b q.1) f) =
        restrBonds (T q.1) (hMul (b q.1) ((dataKind S).rest (enl q.1 (RX + 4)) f)) := by
      funext c
      simp only [restr_apply, hMul_apply, dataKind]
      split_ifs with h1 h2
      · rfl
      · exact absurd (h04 q.1 (hT0 q.1 c h1)) h2
      · rfl
    rw [← hΓr q.1 Φ q.2 hΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e]
  · -- (W1) the output vanishes off `□̃^{R_X+4}`
    rw [hX q] at hΦ
    rw [(hfl q).1] at hy
    refine le_antisymm (dataKind_blk_le S Φ.U _ y (fun c hc => ?_) le_rfl) (dataKind_blk_nonneg S Φ.U _ y)
    have hcy : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
    have hcT : c ∉ T q.1 := fun h => hy (by rw [← hcy]; exact h04 q.1 (hT0 q.1 c h))
    simp only [ContinuousLinearMap.comp_apply]
    rw [hMul_apply, apply_zero_of_not_mem (hΓl q.1 Φ q.2 hΦ) hcT, smul_zero, norm_zero]
  · -- (W1) the bound
    rw [hX q] at hΦ
    rw [(hfl q).1] at hy
    rw [(hfl q).2]
    set Gy : Bp S → ℝ := fun y' => if y'.1 ∈ enl q.1 (RX + 4) then
      Cent * vectorBlockSpacing S y.1 ^ (-2 : ℤ) * Real.exp (-(θ * (ω₁ q).dist y.1 y'.1)) *
        (dataKind (N := N) S).blk Φ.U f y' else 0 with hGy
    have hz := zpow_pos (vectorBlockSpacing_pos S y.1) (-2 : ℤ)
    have hGy0 : ∀ y', 0 ≤ Gy y' := fun y' => by
      simp only [hGy]
      split_ifs
      · have := dataKind_blk_nonneg S Φ.U f y'
        positivity
      · exact le_rfl
    have hsumnn : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q.1 (RX + 4)),
        Real.exp (-(θ * (ω₁ q).dist y.1 y'.1)) * (dataKind (N := N) S).blk Φ.U f y' :=
      Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (dataKind_blk_nonneg S Φ.U f y')
    have hM0 : 0 ≤ 8 * Cent * vectorBlockSpacing S y.1 ^ (-2 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q.1 (RX + 4)),
          Real.exp (-(θ * (ω₁ q).dist y.1 y'.1)) * (dataKind (N := N) S).blk Φ.U f y' := by
      positivity
    refine dataKind_blk_le S Φ.U _ y (fun c hc => ?_) hM0
    have hcy : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
    simp only [ContinuousLinearMap.comp_apply]
    refine (norm_hMul_le (ha q.1) _ c).trans ?_
    by_cases hcT : c ∈ T q.1
    · have hy9 : y.1 ∈ enl q.1 (RX + 9) := by rw [← hcy]; exact h09 q.1 (hT0 q.1 c hcT)
      rw [apply_eq_sum_entry S]
      -- the terms of the sum
      have hterm : ∀ c', ‖entry (Γ q.1 Φ) c c' (hMul (b q.1) f c')‖ ≤
          (if c' ∈ retainedLayerBonds S ΩD then Gy (layerInitialCenter c') else 0) := by
        intro c'
        by_cases hc'T : c' ∈ T q.1
        · rw [if_pos (hTR q.1 hc'T)]
          have hc'4 : (layerInitialCenter c').1 ∈ enl q.1 (RX + 4) := by
            rw [layerInitialCenter_val S hRM]; exact h04 q.1 (hT0 q.1 c' hc'T)
          simp only [hGy, if_pos hc'4]
          have he := hent q.1 Φ q.2 hΦ c c' (hMul (b q.1) f c') hcT hc'T
          rw [hcy] at he
          have hd : (ω₁ q).dist y.1 (layerInitialCenter c').1 ≤ S.dF y.1 (cm c') := by
            rw [layerInitialCenter_val S hRM]
            exact dist_single_le_r (hω₁ q) hy9 _
          have hexp : Real.exp (-(θ * S.dF y.1 (cm c'))) ≤
              Real.exp (-(θ * (ω₁ q).dist y.1 (layerInitialCenter c').1)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hθ))
          have hf : ‖hMul (b q.1) f c'‖ ≤ (dataKind (N := N) S).blk Φ.U f (layerInitialCenter c') :=
            (norm_hMul_le (hb q.1) f c').trans (le_dataKind_blk S Φ.U f rfl)
          have hCz : 0 ≤ Cent * vectorBlockSpacing S y.1 ^ (-2 : ℤ) := by positivity
          calc ‖entry (Γ q.1 Φ) c c' (hMul (b q.1) f c')‖
              ≤ Cent * vectorBlockSpacing S y.1 ^ (-2 : ℤ) * Real.exp (-(θ * S.dF y.1 (cm c'))) *
                ‖hMul (b q.1) f c'‖ := he
            _ ≤ Cent * vectorBlockSpacing S y.1 ^ (-2 : ℤ) *
                Real.exp (-(θ * (ω₁ q).dist y.1 (layerInitialCenter c').1)) *
                (dataKind (N := N) S).blk Φ.U f (layerInitialCenter c') :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp hCz) hf (norm_nonneg _)
                  (mul_nonneg hCz (Real.exp_pos _).le)
        · rw [entry_zero_of_not_mem (hΓr q.1 Φ q.2 hΦ) hc'T, norm_zero]
          split_ifs
          · exact hGy0 _
          · exact le_rfl
      -- the sum over the retained bonds, grouped by the first ends
      have hR8 := retainedKernel_sum_layer_first_end (ΩD := ΩD) hRM Gy hGy0
      have hsub : ∑ c', (if c' ∈ retainedLayerBonds S ΩD then Gy (layerInitialCenter c') else 0) =
          ∑ c' : retainedLayerBonds S ΩD, Gy (layerInitialCenter c'.val) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun c => by simp) _
      have hGsum : ∑ z : Bp S, Gy z = Cent * vectorBlockSpacing S y.1 ^ (-2 : ℤ) *
          ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q.1 (RX + 4)),
            Real.exp (-(θ * (ω₁ q).dist y.1 y'.1)) * (dataKind (N := N) S).blk Φ.U f y' := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [hGy]
        split_ifs
        · ring
        · ring
      calc ‖∑ c', entry (Γ q.1 Φ) c c' (hMul (b q.1) f c')‖
          ≤ ∑ c', ‖entry (Γ q.1 Φ) c c' (hMul (b q.1) f c')‖ := norm_sum_le _ _
        _ ≤ ∑ c', (if c' ∈ retainedLayerBonds S ΩD then Gy (layerInitialCenter c') else 0) :=
            Finset.sum_le_sum fun c' _ => hterm c'
        _ = ∑ c' : retainedLayerBonds S ΩD, Gy (layerInitialCenter c'.val) := hsub
        _ ≤ 8 * ∑ z : Bp S, Gy z := hR8
        _ = _ := by rw [hGsum]; ring
    · rw [apply_zero_of_not_mem (hΓl q.1 Φ q.2 hΦ) hcT, norm_zero]
      exact hM0
  · -- (W2) locality
    rw [hX q] at h
    rw [hloc q.1 Φ Φ' h]
  · -- (W2) holomorphy
    rw [hX q] at hΦ
    exact analyticAt_comp_clm analyticAt_const
      (analyticAt_comp_clm (hholo q.1 U v φ q.2 hv hΦ) analyticAt_const)
  · -- (W2) covariance
    rw [hX q] at hΦ hΦu
    simp only [ContinuousLinearMap.comp_apply]
    rw [hMul_act, hcov q.1 Φ u q.2 hu hΦ hΦu, hMul_act]
  · -- (W3) one walk per cube
    intro q r s hs
    have hcard : s.card ≤ 1 := Finset.card_le_one.2 fun ι hι ι' hι' => by
      have h1 := hs ι hι
      have h2 := hs ι' hι'
      rw [(hfl ι).1] at h1
      rw [(hfl ι').1] at h2
      exact Subtype.ext ((Prod.ext_iff.1 h1).1.trans (Prod.ext_iff.1 h2).1.symm)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (s.card : ℝ) * (8 * Cent) ≤ 1 * (8 * Cent) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h8
      _ = 8 * Cent := one_mul _

end WalkFamilies
end CoreLean

end
