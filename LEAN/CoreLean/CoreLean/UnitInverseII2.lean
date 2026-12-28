module

public import CoreLean.UnitInverseII

@[expose] public section

/-! # `lem:unit-inverse-walks`(ii): the families of the local inverses

BALABAN_CORE.tex, l. 10765. The local inverse is taken as a function of every pair: `gamU 𝔔 r T F q Φ` is
`gamOf T_□ F_□(Φ)` at the pairs admissible for `𝔔` on `□̃^{r+9}` and `0` at the others (so that it is defined, and
continuous in the parameters of `F`, everywhere). `gamU_family`: if `F_□` is local, holomorphic and covariant there, and
has an inverse on the functions on `T_□` with the entries `Ce^{-θd}` at each such pair, then `a_□ gamU b_□` with the
walks `((□, r))` form a family with `(8C, 0, θ)` (`gam_family_p`): `gamU` is local because admissibility on `□̃^{r+9}`
is (`adm_congr`), holomorphic because the pairs near an admissible one are admissible (`adm_eventually`) and `gamOf`
is holomorphic at an invertible point (`gamOf_analyticAt`), and covariant by `gamOf_act`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

omit [NeZero N] in
/-- **Admissibility on `Y` depends on the pair on `Y` only.** -/
lemma adm_congr {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    (Y : Set (Site (SequenceAverages.N0 S))) {Φ Φ' : Quad S N} (h : Φ.EqOn Φ' Y) :
    Admissible hD RW 𝔔 Y Φ ↔ Admissible hD RW 𝔔 Y Φ' :=
  ⟨fun hΦ q r hq hr hsub => (h𝔔.1 q r Φ Φ' (h.mono hsub)).1 (hΦ q r hq hr hsub),
    fun hΦ q r hq hr hsub => (h𝔔.1 q r Φ Φ' (h.mono hsub)).2 (hΦ q r hq hr hsub)⟩

omit [NeZero N] in
/-- **The pairs near an admissible one are admissible** (`IsLocalDomains`: openness among the `𝔤^c`-valued pairs). -/
lemma adm_eventually {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    (Y : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hv : ∀ w, LieCQuad G (v + φ w)) (hΦ : Admissible hD RW 𝔔 Y (Quad.move U v)) :
    ∀ᶠ w in 𝓝 (0 : W), Admissible hD RW 𝔔 Y (Quad.move U (v + φ w)) := by
  have htend : Tendsto (fun w => v + φ w) (𝓝 (0 : W)) (𝓝 v) := by
    have hc : Continuous fun w : W => v + φ w := continuous_const.add φ.continuous
    simpa using hc.tendsto 0
  have hv0 : LieCQuad G v := by simpa using hv 0
  have hall : ∀ i : Cube S hM hR × Fin (RW + 1), ∀ᶠ w in 𝓝 (0 : W),
      (toDomainsDirichlet S hM hR hD).InD i.1 → enl i.1 ((i.2 : ℕ) + 9) ⊆ Y →
        Quad.move U (v + φ w) ∈ 𝔔 i.1 i.2 := by
    intro i
    by_cases h1 : (toDomainsDirichlet S hM hR hD).InD i.1 ∧ enl i.1 ((i.2 : ℕ) + 9) ⊆ Y
    · have h2 := h𝔔.2 i.1 i.2 U v hv0 (hΦ i.1 i.2 h1.1 (Nat.lt_succ_iff.mp i.2.2) h1.2)
      filter_upwards [htend.eventually h2] with w hw
      exact fun _ _ => hw (hv w)
    · exact Filter.Eventually.of_forall fun w h2 h3 => absurd ⟨h2, h3⟩ h1
  filter_upwards [Filter.eventually_all.mpr hall] with w hw
  intro q r hq hr hsub
  exact hw (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

omit [NeZero N] in
/-- **A family restricted along an injection of the index sets** is a family (the majorant sums decrease). -/
lemma IsWalkFamily.embed {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I J : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂} (e : J ↪ I)
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ (fun x => ω (e x)) (fun x => b (e x)) (fun x => K (e x)) := by
  refine ⟨fun x => h.b_nonneg _, fun x => h.reads_last _, fun x => h.vanishes_first _, fun x => h.bound _,
    fun x => h.local_quad _, fun x => h.holo _, fun x => h.covariant _, fun q r s hs => ?_⟩
  have h2 := h.majorant q r (s.map e) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hs x hx
  rw [Finset.sum_map] at h2
  exact h2

/-- **`gamOf` is continuous** in a parameter at the points where the operator is invertible on `T`. -/
lemma gamOf_continuousOn (T : Set (LBond S)) {F : ℝ → Dat} (hF : Continuous F) {s : Set ℝ}
    (hu : ∀ x ∈ s, IsUnit (F x + compRestr T)) : ContinuousOn (fun x => gamOf T (F x)) s := by
  intro x hx
  have h1 : ContinuousAt (fun x => F x + compRestr T) x := (hF.add continuous_const).continuousAt
  have h2 : ContinuousAt Ring.inverse (F x + compRestr T) := by
    obtain ⟨u, hu'⟩ := hu x hx
    rw [← hu']
    exact NormedRing.inverse_continuousAt (R := (LBond S → Mat) →L[ℂ] (LBond S → Mat)) u
  exact ((ContinuousAt.comp (g := Ring.inverse) (f := fun y => F y + compRestr T) h2 h1).sub
    continuousAt_const).continuousWithinAt

/-- **`F'_□` is continuous in `x`.** -/
lemma fsq_continuous (hG : G.LieInput) (T : Set (LBond S)) (Γs : Dat) :
    Continuous fun x : ℝ => FSqG hG T Γs x := by
  have e : (fun x : ℝ => FSqG hG T Γs x) = fun x : ℝ => ((restrBonds T).comp (Γs.comp (restrBonds T))).comp
      (projD hG S) + (restrBonds T).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
        (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)).comp (restrBonds T)) :=
    funext fun x => fsq_split hG T Γs x
  rw [e]
  exact continuous_const.add (continuous_const.clm_comp
    (((Complex.continuous_ofReal.smul continuous_const).add continuous_const).clm_comp continuous_const))

/-- **The local inverse at every pair**: `gamOf T_□ F_□(Φ)` at the pairs admissible on `□̃^{r+9}`, `0` otherwise. -/
def gamU (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (r : ℕ) (T : Cube S hM hR → Set (LBond S))
    (F : Cube S hM hR → Quad S N → Dat) (q : Cube S hM hR) (Φ : Quad S N) : Dat :=
  if Admissible hD RW 𝔔 (enl q (r + 9)) Φ then gamOf (T q) (F q Φ) else 0

/-- **The families of the local inverses** (`lem:unit-inverse-walks`(ii)): `a_□ gamU b_□` with the walks `((□, r))`
form a family with the constants `(8C, 0, θ)`. -/
theorem gamU_family (G : GaugeGroup N) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (h𝔔 : IsLocalDomains G 𝔔) {r : ℕ} (hRM : S.L ≤ S.R * S.L ^ S.mM) (T : Cube S hM hR → Set (LBond S))
    (hTR : ∀ q, T q ⊆ retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT)))) (hT0 : ∀ q c, c ∈ T q → cm c ∈ enl q 0)
    (F : Cube S hM hR → Quad S N → Dat) {Cent θ : ℝ} (hCent : 0 ≤ Cent) (hθ : 0 ≤ θ)
    (hFl : ∀ q Φ, (restrBonds (T q)).comp (F q Φ) = F q Φ) (hFr : ∀ q Φ, (F q Φ).comp (restrBonds (T q)) = F q Φ)
    (hinv : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (r + 9)) Φ →
      ∃ Γ₀ : Dat, (F q Φ).comp Γ₀ = restrBonds (T q) ∧ Γ₀.comp (F q Φ) = restrBonds (T q) ∧
        Γ₀.comp (restrBonds (T q)) = Γ₀ ∧ (restrBonds (T q)).comp Γ₀ = Γ₀ ∧
        ∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hFloc : ∀ q Φ Φ', Φ.EqOn Φ' (enl q (r + 9)) → F q Φ = F q Φ')
    (hFholo : ∀ q (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (toDomainsDirichlet S hM hR hD).InD q → (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW 𝔔 (enl q (r + 9)) (Quad.move U v) →
      AnalyticAt ℂ (fun w => F q (Quad.move U (v + φ w))) 0)
    (hFcov : ∀ q Φ (u : Site (SequenceAverages.N0 S) → GLN), (toDomainsDirichlet S hM hR hD).InD q →
      (∀ x, u x ∈ G.complexified) → Admissible hD RW 𝔔 (enl q (r + 9)) Φ →
      Admissible hD RW 𝔔 (enl q (r + 9)) (Φ.gauge u) → ∀ f,
        F q (Φ.gauge u) ((dataKind S).act u f) = (dataKind S).act u (F q Φ f))
    (a b : Cube S hM hR → LBond S → ℝ) (ha : ∀ q c, |a q c| ≤ 1) (hb : ∀ q c, |b q c| ≤ 1)
    (ω₁ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, r)]) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) 0 θ ω₁ (fun _ => 8 * Cent)
      (fun q Φ => (hMul (a q.1)).comp ((gamU (hD := hD) (RW := RW) 𝔔 r T F q.1 Φ).comp (hMul (b q.1)))) := by
  -- at an admissible pair, `gamU` is the inverse
  have hg : ∀ q Φ (hq : (toDomainsDirichlet S hM hR hD).InD q) (hΦ : Admissible hD RW 𝔔 (enl q (r + 9)) Φ),
      gamU (hD := hD) (RW := RW) 𝔔 r T F q Φ = (hinv q Φ hq hΦ).choose ∧
        IsUnit (F q Φ + compRestr (T q)) := fun q Φ hq hΦ => by
    obtain ⟨h1, h2, h3, h4, -⟩ := (hinv q Φ hq hΦ).choose_spec
    have h := gamOf_eq (T q) (F q Φ) _ (hFl q Φ) (hFr q Φ) h1 h2 h3 h4
    exact ⟨by rw [gamU, if_pos hΦ, h.2], h.1⟩
  refine gam_family_p G 𝔔 hRM T hTR hT0 (gamU (hD := hD) (RW := RW) 𝔔 r T F) 0 hCent hθ
    (fun q Φ hq hΦ => ?_) (fun q Φ hq hΦ => ?_) (fun q Φ hq hΦ c c' Z _ _ => ?_) (fun q Φ Φ' h => ?_)
    (fun q U v W _ _ φ hq hv hΦ => ?_) (fun q Φ u hq hu hΦ hΦu f => ?_) a b ha hb ω₁ hω₁
  · rw [(hg q Φ hq hΦ).1]
    exact (hinv q Φ hq hΦ).choose_spec.2.2.1
  · rw [(hg q Φ hq hΦ).1]
    exact (hinv q Φ hq hΦ).choose_spec.2.2.2.1
  · rw [(hg q Φ hq hΦ).1, zpow_zero, mul_one]
    exact (hinv q Φ hq hΦ).choose_spec.2.2.2.2 c c' Z
  · unfold gamU
    rw [hFloc q Φ Φ' h]
    by_cases hΦ : Admissible hD RW 𝔔 (enl q (r + 9)) Φ
    · rw [if_pos hΦ, if_pos ((adm_congr h𝔔 _ h).1 hΦ)]
    · rw [if_neg hΦ, if_neg fun h' => hΦ ((adm_congr h𝔔 _ h).2 h')]
  · have hev := adm_eventually h𝔔 _ U v φ hv hΦ
    have hu : IsUnit (F q (Quad.move U (v + φ 0)) + compRestr (T q)) := by
      rw [map_zero, add_zero]
      exact (hg q _ hq hΦ).2
    refine (gamOf_analyticAt (T q) (hFholo q U v φ hq hv hΦ) hu).congr ?_
    filter_upwards [hev] with w hw
    show gamOf (T q) (F q (Quad.move U (v + φ w))) = gamU (hD := hD) (RW := RW) 𝔔 r T F q _
    rw [gamU, if_pos hw]
  · have hFc : F q (Φ.gauge u) = (actL u).comp ((F q Φ).comp (actL fun x => (u x)⁻¹)) := by
      ext1 g
      simp only [ContinuousLinearMap.comp_apply, actL_apply]
      conv_lhs => rw [← act_act_inv u g]
      exact hFcov q Φ u hq hu hΦ hΦu _
    rw [gamU, gamU, if_pos hΦu, if_pos hΦ, hFc, gamOf_act]
    simp only [ContinuousLinearMap.comp_apply, actL_apply]
    rw [act_inv_act]

/-- `1_T = 0` for an empty `T`. -/
lemma restr_of_not_nonempty {T : Set (LBond S)} (hT : ¬ T.Nonempty) : restrBonds (N := N) T = 0 := by
  rw [Set.not_nonempty_iff_eq_empty.mp hT]
  exact restr_empty

/-- `F'_□ = 1_{S_□}F'_□1_{S_□}`. -/
lemma fsq_restr (hG : G.LieInput) (T : Set (LBond S)) (Γs : Dat) (x : ℝ) :
    (restrBonds T).comp (FSqG hG T Γs x) = FSqG hG T Γs x ∧ (FSqG hG T Γs x).comp (restrBonds T) = FSqG hG T Γs x := by
  constructor
  · simp only [FSqG]
    conv_lhs => rw [← ContinuousLinearMap.comp_assoc, restr_idem]
  · simp only [FSqG]
    conv_lhs => rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]

/-- **`lem:unit-inverse-walks`(ii)**: the families `a_□Γ^U_□b_□`, `Γ^U_□ = gamU 𝔔'_Γ R_W S_□ F'_□`, from the
inverses of (i) at the pairs admissible for `𝔔'_Γ` (`Γ^U_□ = 0` when `S_□ = ∅`). -/
theorem unit_inverse_ii (hG : G.LieInput) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    (h𝔔' : IsLocalDomains G 𝔔') (hadm : ∀ Y Φ, Admissible hD RW 𝔔' Y Φ → Admissible hD RW 𝔔 Y Φ)
    {CU δU : ℝ} (hδU : 0 ≤ δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K) {KΓ : ℕ} (hKW : KΓ ≤ RW + 9)
    (Sq : Cube S hM hR → Set (LBond S)) (hTR : ∀ q, Sq q ⊆ retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hSq0 : ∀ q c, c ∈ Sq q → cm c ∈ enl q 0) (x : ℝ) {Cent θ : ℝ}
    (hCent : 0 ≤ Cent) (hθ : 0 ≤ θ)
    (hpair : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → (Sq q).Nonempty →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x).comp
          (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)) = restrBonds (Sq q) ∧
        (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)).comp
          (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) = restrBonds (Sq q) ∧
        gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) =
          (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)).comp
            (restrBonds (Sq q)) ∧
        gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) =
          (restrBonds (Sq q)).comp
            (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)) ∧
        ∀ c c' Z, ‖entry (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x))
          c c' Z‖ ≤ Cent * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (a b' : Cube S hM hR → LBond S → ℝ) (ha : ∀ q c, |a q c| ≤ 1) (hb : ∀ q c, |b' q c| ≤ 1)
    (ω₁ : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, RW)]) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔' (8 * Cent) 0 θ ω₁ (fun _ => 8 * Cent)
      (fun q Φ => (hMul (a q.1)).comp ((gamU (hD := hD) (RW := RW) 𝔔' RW Sq
        (fun q Φ => FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) q.1 Φ).comp (hMul (b' q.1)))) := by
  have hsub : ∀ q : Cube S hM hR, enl q KΓ ⊆ enl q (RW + 9) := fun q => enl_mono q hKW
  refine gamU_family (hD := hD) (RW := RW) G 𝔔' h𝔔' hRM Sq hTR hSq0 _ hCent hθ
    (fun q Φ => (fsq_restr hG _ _ x).1) (fun q Φ => (fsq_restr hG _ _ x).2) (fun q Φ hq hΦ => ?_)
    (fun q Φ Φ' h => fsq_local hG hK (enl q KΓ) (Sq q) x Φ Φ' (h.mono (hsub q)))
    (fun q U v W _ _ φ hq hv hΦ => fsq_analytic hG hRM hδU hK h𝔔 (enl q KΓ) (Sq q) x U v φ hv
      ((hadm _ _ hΦ).mono (hsub q)))
    (fun q Φ u hq hu hΦ hΦu f => fsq_cov hG hRM hδU hK (enl q KΓ) (Sq q) x Φ u hu ((hadm _ _ hΦ).mono (hsub q))
      ((hadm _ _ hΦu).mono (hsub q)) f) a b' ha hb ω₁ hω₁
  by_cases hne : (Sq q).Nonempty
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hpair q Φ hq hne hΦ
    exact ⟨_, h1, h2, h3.symm, h4.symm, h5⟩
  · have h0 := restr_of_not_nonempty (N := N) hne
    refine ⟨0, ?_, ?_, ?_, ?_, fun c c' Z => ?_⟩
    · rw [h0, ContinuousLinearMap.comp_zero]
    · rw [h0, ContinuousLinearMap.zero_comp]
    · rw [ContinuousLinearMap.zero_comp]
    · rw [ContinuousLinearMap.comp_zero]
    · have e : entry (0 : Dat) c c' Z = 0 := rfl
      rw [e, norm_zero]
      positivity

end WalkFamilies
end CoreLean

end
