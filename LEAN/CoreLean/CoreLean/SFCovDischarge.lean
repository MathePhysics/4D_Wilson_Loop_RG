/-
The cone condition `QGood` of the localized covariance at a small field on the torus: for a regular field `X` with
`α₁L` small, `QGood` holds at every point of `𝐁` for `𝐔 = e^{iX}`. The cone below a point `y` of `𝐁` of scale `j` is
the set of the points `img(l, x)` of the levels `l ≤ j` with `|x|_∞ ≤ (L^j - L^l)/2` (`cone_QGood`), which lies in
the region of `levels_expX`; there `M^l(e^{iX}) = e^{iA'_l}` with `‖A'_l‖ ≤ K_o α₁L·L^{-(j-l)}`, and `core_good`
with `goodAt_local` gives the smallness of the exponents of the transports (`expsG_cone`).
-/
import CoreLean.SFCovarianceLoc1

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths
  RegularAverages BlockPaths AxialStraightLattice AxialReference

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

lemma Hw_succ' (h l : ℕ) : Hw h (l + 1) l = h * Lz h ^ l := by
  unfold Hw
  have e : Lz h ^ (l + 1) - Lz h ^ l = 2 * (h * Lz h ^ l) := by unfold Lz; ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]

lemma Hw_step (h j l : ℕ) : Hw h j l = Hw h j (l + 1) + h * Lz h ^ l := by
  rw [Hw_add h j (l + 1) l, Hw_succ']

set_option maxHeartbeats 3200000 in
/-- **`thm:propagators`(iii) at a small field, the cone condition**: there is `c > 0` such that for a regular field
`X` with `α₁L ≤ c`, the exponents of the transports of the averaged configurations of `e^{iX}` are small on the cone
below every point of `𝐁`. -/
theorem QGood_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c),
      ∀ y : SequenceIndex.BPt S, SFCov.QGood (SequenceAverages.hS S) S.mT S.k (cfgX X) y.1.1
        (SequenceAverages.crd S y.1.1 y.1.2) := by
  classical
  obtain ⟨c1, Ko, hc1, hKo, hlev⟩ := LevelsBridge.levels_expX h₀ G hGc hN hh₀
  obtain ⟨c2, hc2, hcg⟩ := core_good (N := N) h₀ 0
  set c := min c1 (c2 / (Ko + 1)) with hc_def
  have hc0 : 0 < c := lt_min hc1 (by positivity)
  refine ⟨c, hc0, ?_⟩
  intro S hSL
  subst hSL
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  intro hRM hn X α₁ hX hα0 hαc y
  -- the point of `detB`
  have hinj := emb_injective (N := SequenceAverages.N0 S) (L := S.L) (k := S.k) (m := S.mT) S.Lpos
    (SequenceAverages.N0_eq S)
  obtain ⟨⟨j, t⟩, hjk, ⟨hΩ, hTL⟩, hn'⟩ := y
  obtain ⟨yf, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]; exact T_zero_of_mem S hTL
  have hlat : InLat S.L j yf := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) yf).2 hTL
  have hsc : jj yf = j := by
    have h1 : j ≤ jj yf := ((S.toDomSeq).mem_iff yf j).1 (S.mem_toDomSeq_Ω.2 hΩ)
    have h2 : ¬ (j + 1 ≤ jj yf) := fun h => hn' (S.mem_toDomSeq_Ω.1 (((S.toDomSeq).mem_iff yf (j + 1)).2 h))
    omega
  have hy : yf ∈ detB S.toDomSeq := (mem_detB_iff_inLat S yf).2 (by rw [hsc]; exact hlat)
  show SFCov.QGood h S.mT S.k (cfgX X) j (SequenceAverages.crd S j (S.ef yf))
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  -- the constants
  set t' : ℝ := α₁ * S.L
  have ht0 : 0 ≤ t' := by positivity
  have ht1 : t' ≤ c1 := hαc.trans (min_le_left _ _)
  have hKt : Ko * t' ≤ c2 := by
    have h2 : t' ≤ c2 / (Ko + 1) := hαc.trans (min_le_right _ _)
    calc Ko * t' ≤ Ko * (c2 / (Ko + 1)) := mul_le_mul_of_nonneg_left h2 hKo
      _ ≤ (Ko + 1) * (c2 / (Ko + 1)) := by gcongr; linarith
      _ = c2 := by field_simp
  have hLr : (((2 * h + 1 : ℕ)) : ℝ) = S.L := Lr_hS S
  have hcfg : cfgX X = moveC oneC X := by
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  -- the field on the region of the level `0`
  have hXb : ∀ ρ x, BoxGeometry.Lat (Lz h) 0 x → Rg h j 0 0 x → Rg h j 0 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ := by
    intro ρ x _ h1 h2
    rw [show base 0 = yf from baseOf_zero S hlat, img_zero, hLr]
    have := detB_region_field S hRM hy hX hα0 ρ x (by rw [hsc]; exact h1) (by rw [hsc]; exact h2)
    rw [hsc] at this
    simpa [t', mul_assoc] using this
  have hlev' := hlev S.mT S.k j 0 hjk hn c0 X t' hXb ht0 ht1
  -- the smallness of the exponents on the cone
  have hexps : ∀ l, l < j → ∀ x', BoxGeometry.Lat (Lz h) (l + 1) x' →
      (∀ σ, -Hw h j (l + 1) ≤ x' σ ∧ x' σ ≤ Hw h j (l + 1)) →
      ∀ xx i, ‖expsG (Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l)
        (img h (base l) l x') h xx i‖ ≤ 1 / 1024 := by
    intro l hl x' hx' hxb
    have hnl := hn l
    have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
      (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
    set Vl := Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l
    set P : Fin 4 → Site (nn h S.mT S.k l) → Prop := fun ν z => ∃ x, BoxGeometry.Lat (Lz h) l x ∧
      Rg h j 0 l x ∧ Rg h j 0 l (x + Lz h ^ l • Pi.single ν 1) ∧ z = img h (base l) l x
    set α' : ℝ := Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹
    have hα'0 : 0 ≤ α' := by positivity
    have hα'c : α' ≤ c2 := by
      have hq : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
      have : α' ≤ Ko * t' := by
        simp only [α']; exact mul_le_of_le_one_right (by positivity) hq
      linarith
    have hex : ∀ ν z, P ν z → ∃ A : Mat, Vl ν z = expU (Complex.I • A) ∧ ‖A‖ ≤ α' := by
      rintro ν z ⟨x, hx, h1, h2, rfl⟩
      obtain ⟨A, hA, hAn⟩ := hlev' l hl.le ν x hx h1 h2
      exact ⟨A, by simp only [Vl, hcfg]; exact hA, hAn⟩
    set A' : Fin 4 → Site (nn h S.mT S.k l) → Mat := fun ν z => if hz : P ν z then (hex ν z hz).choose else 0
    have hA'b : ∀ ν z, ‖A' ν z‖ ≤ α' := fun ν z => by
      simp only [A']
      split_ifs with hz
      · exact (hex ν z hz).choose_spec.2
      · simpa using hα'0
    have hA'eq : ∀ ν z, P ν z → Vl ν z = moveC oneC A' ν z := fun ν z hz => by
      have hc := (hex ν z hz).choose_spec.1
      simp only [moveC, A', dif_pos hz, RelativeAverage.oneC, mul_one]
      exact hc
    have hgood := (hcg oneC LevelsBridge.oneC_gauge hnl (img h (base l) l x') 0 α' le_rfl hα'0 hc2.le hα'c
      (fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, RegularAverages.hs_zero']) A'
      (fun ρ z _ => hA'b ρ z)).1
    have hHw := Hw_step h j l
    have hLp : (0 : ℤ) ≤ Lz h ^ l := pow_nonneg (by unfold Lz; omega) _
    have hLj : (0 : ℤ) ≤ Lz h ^ j := pow_nonneg (by unfold Lz; omega) _
    have hagree : ∀ μ z, Bm (img h (base l) l x') h z → Bm (img h (base l) l x') h (z + unit _ μ) →
        Vl μ z = moveC oneC A' μ z := by
      intro μ z hz hz'
      refine hA'eq μ z ⟨x' + Lz h ^ l • rep (img h (base l) l x') h z, ?_, ?_, ?_, ?_⟩
      · intro σ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact (hx'l σ).add (dvd_mul_right _ _)
      · intro σ
        have hr := hz σ
        have hb := hxb σ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hm1 : -(h : ℤ) * Lz h ^ l ≤ Lz h ^ l * rep (img h (base l) l x') h z σ := by nlinarith [hr.1]
        have hm2 : Lz h ^ l * rep (img h (base l) l x') h z σ ≤ (h : ℤ) * Lz h ^ l := by nlinarith [hr.2]
        refine ⟨by linarith, ?_⟩
        have : (0 : ℤ) ≤ if σ = 0 ∨ σ = 0 then Lz h ^ j else 0 := by split_ifs <;> omega
        linarith
      · have hrs := StraightExtension.rep_succ (hn l) (μ := 0) (Or.inl hz) μ
        intro σ
        have hr := hz' σ
        rw [hrs] at hr
        have hb := hxb σ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        have hm1 : -(h : ℤ) * Lz h ^ l ≤
            Lz h ^ l * (rep (img h (base l) l x') h z σ + Pi.single (M := fun _ : Fin 4 => ℤ) μ 1 σ) := by
          nlinarith [hr.1]
        have hm2 : Lz h ^ l * (rep (img h (base l) l x') h z σ + Pi.single (M := fun _ : Fin 4 => ℤ) μ 1 σ) ≤
            (h : ℤ) * Lz h ^ l := by nlinarith [hr.2]
        have e : x' σ + Lz h ^ l * rep (img h (base l) l x') h z σ + Lz h ^ l * Pi.single (M := fun _ : Fin 4 => ℤ) μ 1 σ =
            x' σ + Lz h ^ l * (rep (img h (base l) l x') h z σ + Pi.single (M := fun _ : Fin 4 => ℤ) μ 1 σ) := by ring
        rw [e]
        refine ⟨by linarith, ?_⟩
        have : (0 : ℤ) ≤ if σ = 0 ∨ σ = 0 then Lz h ^ j else 0 := by split_ifs <;> omega
        linarith
      · rw [← img_add (base l) hx'l, StraightExtension.ofs_rep]
    have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l)
    have hgV := (goodAt_local h42 hagree).2 hgood
    exact fun xx i => hgV.expsG_le xx i
  -- the induction over the levels
  have key : ∀ l, l ≤ j → ∀ x', BoxGeometry.Lat (Lz h) l x' → (∀ σ, -Hw h j l ≤ x' σ ∧ x' σ ≤ Hw h j l) →
      SFCov.QGood h S.mT S.k (cfgX X) l (img h (base l) l x') := by
    intro l
    induction l with
    | zero => intro _ _ _ _; trivial
    | succ l ih =>
        intro hl x' hx' hxb
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        refine ⟨?_, fun xx => ?_⟩
        · rw [hup]; exact hexps l (by omega) x' hx' hxb
        · have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
            (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
          rw [hup, img_add (base l) hx'l]
          refine ih (by omega) _ (fun σ => ?_) (fun σ => ?_)
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact (hx'l σ).add (dvd_mul_right _ _)
          · have hv := offP_inM h xx σ
            have hb := hxb σ
            have hHw := Hw_step h j l
            have hLp : (0 : ℤ) ≤ Lz h ^ l := pow_nonneg (by unfold Lz; omega) _
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hm1 : -(h : ℤ) * Lz h ^ l ≤ Lz h ^ l * offP h xx σ := by nlinarith [hv.1]
            have hm2 : Lz h ^ l * offP h xx σ ≤ (h : ℤ) * Lz h ^ l := by nlinarith [hv.2]
            constructor <;> linarith
  have h0 := key j le_rfl 0 (fun σ => dvd_zero _) (fun σ => by simp [Hw])
  have himg : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [himg] at h0
  exact h0

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(iii) for `G'`, `P`, `R`, and the block inverse on the torus**: there is `c > 0` such that for a
regular field `X` with `α₁L ≤ c` and a gauge transformation `u` with values in `G^c` which changes the norm by at
most a factor `2` under `Ad`, `G'(𝐔^u)Ad_u = Ad_uG'(𝐔)`, the same for `P` and `R`, and the kernel of
`(Q'G'²Q'^*)^{-1}` is conjugated by `u_𝐁`, at `𝐔 = e^{iX}`. -/
theorem cov0_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified)
      (hu : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site NF)),
      (∀ lam : Site NF → Mat,
        SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun z => Ad (u z) (lam z)) =
        fun x => Ad (u x) (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD lam x)) ∧
      (∀ lam : Site NF → Mat,
        SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun z => Ad (u z) (lam z)) =
        fun x => Ad (u x) (SequenceOperators.Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD lam x)) ∧
      (∀ lam : Site NF → Mat,
        SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD
          (fun z => Ad (u z) (lam z)) =
        fun x => Ad (u x) (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD lam x)) ∧
      (∀ μ : SequenceIndex.BPt S → Mat,
        CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
          (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat))
            ((cfgX X).gauge u) aa ΩD)
            (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u))
            (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u)))
          (fun y => Ad (SFCov.uB S u y) (μ y)) =
        fun y => Ad (SFCov.uB S u y) (CompressedInverse.cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
          (CompressedInverse.Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD)
            (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X))
            (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X))) μ y)) := by
  obtain ⟨c, hc, hQ⟩ := QGood_torus h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X α₁ hX hα0 hαc u huG hu aa ΩD => ?_⟩
  subst hSL
  have hY := hQ S rfl hRM hn hX hα0 hαc
  exact ⟨SFCov.Gp_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD, SFCov.Ps_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD,
    SFCov.Rs_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD, SFCov.blockInv_gauge_loc S hG (cfgX X) u huG hu hY aa ΩD⟩

/-- The block of a point of the region of the level `l + 1` lies in the region of the level `l`. -/
lemma rg_bm {h j l : ℕ} {κ0 : Fin 4} {x' v : Fin 4 → ℤ} (h1 : Rg h j κ0 (l + 1) x') (hv : InM h v) :
    Rg h j κ0 l (x' + Lz h ^ l • v) := by
  have hHw := Hw_step h j l
  have hLp : (0 : ℤ) ≤ Lz h ^ l := pow_nonneg (by unfold Lz; omega) _
  intro σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have b1 := h1 σ
  have hm1 : -(h : ℤ) * Lz h ^ l ≤ Lz h ^ l * v σ := by nlinarith [(hv σ).1]
  have hm2 : Lz h ^ l * v σ ≤ (h : ℤ) * Lz h ^ l := by nlinarith [(hv σ).2]
  constructor <;> linarith [b1.1, b1.2]

/-- The two blocks of a bond of the level `l + 1` whose ends lie in the region of the level `l + 1` lie in the region
of the level `l`. -/
lemma rg_box {h j l : ℕ} {κ0 κ : Fin 4} {x' v : Fin 4 → ℤ}
    (h1 : Rg h j κ0 (l + 1) x') (h2 : Rg h j κ0 (l + 1) (x' + Lz h ^ (l + 1) • Pi.single κ 1))
    (hv : InM h v ∨ InP h κ v) : Rg h j κ0 l (x' + Lz h ^ l • v) := by
  rcases hv with hv | hv
  · exact rg_bm h1 hv
  have hHw := Hw_step h j l
  have hLp : (0 : ℤ) ≤ Lz h ^ l := pow_nonneg (by unfold Lz; omega) _
  have hLs : Lz h ^ (l + 1) = Lz h ^ l * (2 * h + 1) := by rw [pow_succ]; rfl
  intro σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have b1 := h1 σ
  have b2 := h2 σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at b2
  by_cases hσ : σ = κ
  · subst hσ
    obtain ⟨-, hk⟩ := hv σ
    obtain ⟨hk1, hk2⟩ := hk rfl
    simp only [Pi.single_eq_same, mul_one, hLs] at b2
    have hm1 : -(h : ℤ) * Lz h ^ l ≤ Lz h ^ l * (v σ - (2 * h + 1)) := by nlinarith
    have hm2 : Lz h ^ l * (v σ - (2 * h + 1)) ≤ (h : ℤ) * Lz h ^ l := by nlinarith
    have e : x' σ + Lz h ^ l * v σ = (x' σ + Lz h ^ l * (2 * h + 1)) + Lz h ^ l * (v σ - (2 * h + 1)) := by ring
    rw [e]
    constructor <;> linarith [b2.1, b2.2]
  · obtain ⟨hk, -⟩ := hv σ
    obtain ⟨hk1, hk2⟩ := hk hσ
    have hm1 : -(h : ℤ) * Lz h ^ l ≤ Lz h ^ l * v σ := by nlinarith
    have hm2 : Lz h ^ l * v σ ≤ (h : ℤ) * Lz h ^ l := by nlinarith
    constructor <;> linarith [b1.1, b1.2]

set_option maxHeartbeats 6400000 in
-- Propagating the conditions through the cone uses dependent level indices.
/-- The cone condition for `1`-forms follows from small logarithms on the
fine region of the averaging bond. -/
theorem QGood1_of_region_active (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      ∀ (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
        {j : ℕ} {y : Site NF} {κ : Fin 4}, (j, y, κ) ∈ QB S →
        ∀ {X : Form1 N NF} {t : ℝ}, 0 ≤ t → t ≤ c →
        (∀ ρ (x : Fin 4 → ℤ), Rg (SequenceAverages.hS S) j κ 0 x →
          Rg (SequenceAverages.hS S) j κ 0 (x + Lz (SequenceAverages.hS S) ^ 0 • Pi.single ρ 1) →
            ‖X ρ (y + fun σ => (x σ : ZMod NF))‖ ≤ t * ((S.L : ℝ) ^ j)⁻¹) →
        SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k (cfgX X) j κ (SequenceAverages.crd S j (S.ef y)) := by
  classical
  obtain ⟨c1, Ko, hc1, hKo, hlev⟩ := LevelsBridge.levels_expX_active h₀ G hGc hN hh₀
  have hcg : ∀ μ : Fin 4, ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h₀ + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h₀) (hiD h₀ μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h₀ μ ρ z → ‖A' ρ z‖ ≤ α₁) →
          GoodAt (moveC U A') y h₀ ∧ GoodAt (moveC U A') (cPlus y μ h₀) h₀ ∧ LoopsGood (moveC U A') y μ h₀ ∧
          ∀ B : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h₀ μ ρ z → B ρ z = 0) →
            Qlin (moveC U A') y μ h₀ B = 0 := fun μ => core_good (N := N) h₀ μ
  choose c2f hc2f hcgf using hcg
  set c2 := min (min (c2f 0) (c2f 1)) (min (c2f 2) (c2f 3))
  have hc2 : 0 < c2 := lt_min (lt_min (hc2f 0) (hc2f 1)) (lt_min (hc2f 2) (hc2f 3))
  have hc2le : ∀ μ, c2 ≤ c2f μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set c := min c1 (c2 / (Ko + 1)) with hc_def
  have hc0 : 0 < c := lt_min hc1 (by positivity)
  refine ⟨c, hc0, ?_⟩
  intro S hSL
  subst hSL
  set h := SequenceAverages.hS S with hhd
  intro hn j yf κ0 hq X t' ht0 htc hX
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk', hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  have ht1 : t' ≤ c1 := htc.trans (min_le_left _ _)
  have hKt : Ko * t' ≤ c2 := by
    have h2 : t' ≤ c2 / (Ko + 1) := htc.trans (min_le_right _ _)
    calc Ko * t' ≤ Ko * (c2 / (Ko + 1)) := mul_le_mul_of_nonneg_left h2 hKo
      _ ≤ (Ko + 1) * (c2 / (Ko + 1)) := by gcongr; linarith
      _ = c2 := by field_simp
  have hLr : (((2 * h + 1 : ℕ)) : ℝ) = S.L := Lr_hS S
  have hcfg : cfgX X = moveC oneC X := by
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  have hXb : ∀ ρ x, BoxGeometry.Lat (Lz h) 0 x → Rg h j κ0 0 x → Rg h j κ0 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ := by
    intro ρ x _ h1 h2
    rw [show base 0 = yf from baseOf_zero S hlat, img_zero, hLr]
    exact hX ρ x h1 h2
  have hlev' := hlev S.mT S.k j κ0 hjk hn c0 X t' hXb ht0 ht1
  -- the field `A'` of the level `l` and the agreement on the region
  have hlevel : ∀ l, l < j → ∃ A' : Fin 4 → Site (nn h S.mT S.k l) → Mat,
      (∀ ν z, ‖A' ν z‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹) ∧
      ∀ ν x, BoxGeometry.Lat (Lz h) l x → Rg h j κ0 l x → Rg h j κ0 l (x + Lz h ^ l • Pi.single ν 1) →
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν (img h (base l) l x) =
          moveC oneC A' ν (img h (base l) l x) := by
    intro l hl
    set P : Fin 4 → Site (nn h S.mT S.k l) → Prop := fun ν z => ∃ x, BoxGeometry.Lat (Lz h) l x ∧
      Rg h j κ0 l x ∧ Rg h j κ0 l (x + Lz h ^ l • Pi.single ν 1) ∧ z = img h (base l) l x
    have hex : ∀ ν z, P ν z → ∃ A : Mat,
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν z = expU (Complex.I • A) ∧
          ‖A‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ := by
      rintro ν z ⟨x, hx, h1, h2, rfl⟩
      obtain ⟨A, hA, hAn⟩ := hlev' l hl.le ν x hx h1 h2
      exact ⟨A, by rw [hcfg]; exact hA, hAn⟩
    refine ⟨fun ν z => if hz : P ν z then (hex ν z hz).choose else 0, fun ν z => ?_, fun ν x hx h1 h2 => ?_⟩
    · simp only
      split_ifs with hz
      · exact (hex ν z hz).choose_spec.2
      · simp only [norm_zero]; positivity
    · have hz : P ν (img h (base l) l x) := ⟨x, hx, h1, h2, rfl⟩
      have hc := (hex ν _ hz).choose_spec.1
      simp only [moveC, dif_pos hz, RelativeAverage.oneC, mul_one]
      exact hc
  have hα'c : ∀ l μ, Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ c2f μ := fun l μ => by
    have hq' : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
    have : Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ Ko * t' :=
      mul_le_of_le_one_right (by positivity) hq'
    linarith [hc2le μ]
  -- the sites of a box as images of the region
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l, l < S.k → ∀ x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l hlk x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l hlk) hw ν, smul_add, add_assoc]
  -- `GoodAt` at a point of the region of the level `l + 1`
  have hgoodpt : ∀ l, l < j → ∀ x'', BoxGeometry.Lat (Lz h) (l + 1) x'' → Rg h j κ0 (l + 1) x'' →
      GoodAt (Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l) (img h (base l) l x'') h := by
    intro l hl x'' hx'' hr''
    obtain ⟨A', hA'b, hA'eq⟩ := hlevel l hl
    have hx''l : BoxGeometry.Lat (Lz h) l x'' := fun σ => (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx'' σ)
    have hg := (hcgf κ0 oneC LevelsBridge.oneC_gauge (hn l (hl.trans_le hjk)) (img h (base l) l x'') 0 _ le_rfl (by positivity)
      (hc2f κ0).le (hα'c l κ0)
      (fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, RegularAverages.hs_zero']) A'
      (fun ρ z _ => hA'b ρ z)).1
    have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l (by omega))
    refine (goodAt_local h42 fun μ z hz hz' => ?_).2 hg
    rw [himg l x'' z hx''l]
    refine hA'eq μ _ (hlatv l x'' _ hx''l) (rg_bm hr'' hz) ?_
    rw [hsucc l (by omega) x'' z κ0 μ (Or.inl hz)]
    exact rg_bm hr'' hz'
  -- the induction over the levels
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j κ0 l x' →
      Rg h j κ0 l (x' + Lz h ^ l • Pi.single κ 1) →
      SFCov.QGood1 h S.mT S.k (cfgX X) l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero => intro _ _ _ _ _ _; trivial
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        have hcP : cPlus (img h (base l) l x') κ h = img h (base l) l (x' + Lz h ^ (l + 1) • Pi.single κ 1) := by
          unfold cPlus
          rw [img_add (base l) hx'l]
          congr 1
          funext σ
          by_cases hσ : σ = κ
          · subst hσ; simp [Pi.single_apply, pow_succ, Lz]
          · simp [Pi.single_apply, hσ]
        have hlat2 : BoxGeometry.Lat (Lz h) (l + 1) (x' + Lz h ^ (l + 1) • Pi.single κ 1) := hlatv (l + 1) x' _ hx'
        obtain ⟨A', hA'b, hA'eq⟩ := hlevel l (by omega)
        have hcore := hcgf κ oneC LevelsBridge.oneC_gauge (hn l hlk) (img h (base l) l x') 0 _ le_rfl (by positivity)
          (hc2f κ).le (hα'c l κ)
          (fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, RegularAverages.hs_zero']) A'
          (fun ρ z _ => hA'b ρ z)
        have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l (by omega))
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hup]; exact hgoodpt l (by omega) x' hx' h1
        · rw [hup, hcP]; exact hgoodpt l (by omega) _ hlat2 h2
        · rw [hup]
          refine (loopsGood_local h42 fun ν z hz hz' => ?_).2 hcore.2.2.1
          rw [himg l x' z hx'l]
          refine hA'eq ν _ (hlatv l x' _ hx'l) (rg_box h1 h2 hz) ?_
          rw [hsucc l (by omega) x' z κ ν hz]
          exact rg_box h1 h2 hz'
        · intro ρ z hb
          rw [hup] at hb
          rw [himg l x' z hx'l]
          refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
          rw [hsucc l (by omega) x' z κ ρ hb.1]
          exact rg_box h1 h2 hb.2
  have h0 := key j le_rfl κ0 0 (fun σ => dvd_zero _) (fun σ => by
      have : (0 : ℤ) ≤ if σ = κ0 ∨ σ = κ0 then Lz h ^ j else 0 := by
        split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩)
    (fun σ => by
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      by_cases hσ : σ = κ0
      · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
      · simp [Pi.single_apply, hσ])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

/-- Version with a bound on the whole sequence of levels. -/
theorem QGood1_of_region (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      ∀ (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
        {j : ℕ} {y : Site NF} {κ : Fin 4}, (j, y, κ) ∈ QB S →
        ∀ {X : Form1 N NF} {t : ℝ}, 0 ≤ t → t ≤ c →
        (∀ ρ (x : Fin 4 → ℤ), Rg (SequenceAverages.hS S) j κ 0 x →
          Rg (SequenceAverages.hS S) j κ 0 (x + Lz (SequenceAverages.hS S) ^ 0 • Pi.single ρ 1) →
            ‖X ρ (y + fun σ => (x σ : ZMod NF))‖ ≤ t * ((S.L : ℝ) ^ j)⁻¹) →
        SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k (cfgX X) j κ (SequenceAverages.crd S j (S.ef y)) := by
  obtain ⟨c, hc, hbound⟩ := QGood1_of_region_active h₀ hh₀ G hGc hN
  refine ⟨c, hc, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

/-- For a regular field `X` with `α₁L` sufficiently small, the averaging
conditions hold on the cone below every layer bond. -/
theorem QGood1_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c),
      ∀ c : SequenceIndex.LBond S, SFCov.QGood1 (SequenceAverages.hS S) S.mT S.k (cfgX X) c.1.1 c.1.2.2
        (SequenceAverages.crd S c.1.1 c.1.2.1) := by
  obtain ⟨c, hc, hgood⟩ := QGood1_of_region h₀ hh₀ G hGc hN
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn X α₁ hX hα0 hαc cb
  obtain ⟨⟨j, t, κ⟩, hjk, ht, hend, hn1, hn2⟩ := cb
  obtain ⟨y, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
    exact T_zero_of_mem S ht
  have hlat : InLat S.L j y := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y).2 ht
  have hq : (j, y, κ) ∈ QB S := by
    simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and]
    refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, hlat, ht, ?_, hn1, ?_⟩ <;> rw [bend_eq_step] <;> assumption
  exact hgood S hSL hn hq (by positivity) hαc (fun ρ x hx hx' => region_field S hRM hq hX hα0 ρ x hx hx')

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(iii) for `G` and `Δ_𝖺` on the torus**: there is `c > 0` such that for a regular field `X` with
`α₁L ≤ c` and a gauge transformation `u` with values in `G^c` which changes the norm by at most a factor `2` under
`Ad`, `G(𝐔^u)Ad_u = Ad_uG(𝐔)` and `Δ_𝖺(𝐔^u)Ad_u = Ad_uΔ_𝖺(𝐔)` at `𝐔 = e^{iX}`. -/
theorem cov1_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (huG : ∀ x, u x ∈ G.complexified)
      (hu : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖) (aa : ℝ) (ΩD : Set (Site NF))
      (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      (∀ A : Form1 N NF,
        SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD ha (AdF1 u A) =
          AdF1 u (SequenceOperators.Gs S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha A)) ∧
      SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) ((cfgX X).gauge u) aa ΩD ha *
          SFCov.AdL1 S u =
        SFCov.AdL1 S u * SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) aa ΩD ha := by
  obtain ⟨c, hc, hQ⟩ := QGood_torus h₀ hh₀ G hGc hN
  obtain ⟨c', hc', hQ1⟩ := QGood1_torus h₀ hh₀ G hGc hN
  refine ⟨min c c', lt_min hc hc', fun S hSL hRM hn X α₁ hX hα0 hαc u huG hu aa ΩD ha => ?_⟩
  subst hSL
  have hY := hQ S rfl hRM hn hX hα0 (hαc.trans (min_le_left _ _))
  have hg := hQ1 S rfl hRM hn hX hα0 (hαc.trans (min_le_right _ _))
  exact ⟨fun A => SFCov.Gs_gauge_loc S hG (cfgX X) u huG hu hn hg hY aa ΩD ha A,
    SFCov.DeltaA_gauge_loc S hG (cfgX X) u huG hu hn hg hY aa ΩD ha⟩

end SFBounds
end CoreLean

end
