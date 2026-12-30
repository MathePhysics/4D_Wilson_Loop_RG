module

public import CoreLean.WilsonLoop.Core.CellSmoothGauge
public import CoreLean.WilsonLoop.Core.ChainSecondEntry
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.ContractedLayers
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.FinerRealTerm
public import CoreLean.WilsonLoop.Core.LabelBoundaryTerm
public import CoreLean.WilsonLoop.Core.RPartLink
public import CoreLean.WilsonLoop.Core.SpaceNumbers

/-!
# The gauge of the cubes about a corner at a regular field

Core (`BALABAN_CORE.tex`), the proof of `prop:lower-scale-chain`, "The smoothness of the pairs", for the terms of the second family and the `𝐑`-terms: a field which is regular in the unit `a_p` near a point is `e^{ia₀A}` in a gauge with
values in `G` on the `2⁴` cubes of `π_p` about a corner one of which contains the point, with a form `A` with values in `𝔤` and with `a_p‖A‖` and `a_p²‖∂A‖` at most a multiple of `Mα`
(`exists_gaugeOn_octant_siteBox`).  This is the hypothesis on the gauge in `TrivTerm.norm_real_sub_le`, which gives the bound of one term of a scale `j < p` whose domain contains a cube near which the field is regular in the unit `a_p`
(`exists_norm_finer_real_sub_le`).
-/

@[expose] public section

open Finset _root_.CoreLean.Blocks
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkFamilies PairConcrete RetainedSmallField Cubes _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Two cubes about one corner touch. -/
theorem near_of_mem_octant {m : ℕ} [NeZero m] {q c c' : Fin 4 → ZMod m} (h : c ∈ octant q) (h' : c' ∈ octant q) : Near 1 c c' := by
  have h1 := (mem_filter.1 h).2
  have h2 := (mem_filter.1 h').2
  have h3 : ∀ μ, ∃ d : ℤ, |d| ≤ ((1 : ℕ) : ℤ) ∧ c' μ = c μ + (d : ZMod m) := fun μ => by
    rcases h1 μ with e | e <;> rcases h2 μ with e' | e'
    · exact ⟨0, by norm_num, by rw [e, e']; simp⟩
    · exact ⟨1, by norm_num, by rw [e, e']; simp⟩
    · exact ⟨-1, by norm_num, by rw [e, e']; simp⟩
    · exact ⟨0, by norm_num, by rw [e, e']; simp⟩
  choose d hd hd' using h3
  exact near_iff_exists_int.2 ⟨d, hd, funext hd'⟩

/-- **The gauge of the cubes about a corner at a field which is regular near one of their points** (Core `lem:box-gauge`, "The gauge of the cell"). -/
theorem exists_gaugeOn_octant_siteBox (hG : G.LieInput) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c Bt : ℝ), 0 < c ∧ 0 ≤ Bt ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {p : ℕ}, 1 ≤ p → p + 1 ≤ C.k →
      ∀ (hp : p ≤ D.toSeqDom.k) (q : (stepGrid D.toSeqDom hp).Idx) {y : Site C.size}, (stepGrid D.toSeqDom hp).cubeOf (y.cast D.size_eq_N0) ∈ octant q →
      ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size}, (∀ q ∈ plaquettesIn (siteBox y (12 * (C.M * C.L ^ p))), (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) →
      (∀ b ∈ innerBondsIn (siteBox y (12 * (C.M * C.L ^ p))), ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ α / C.spacing p ^ 3) →
      ∀ {T : ℝ}, Bt * (C.M * α) ≤ T → T ≤ 1 / 64 → ∃ v A, GaugeOn G D.toSeqDom (gset D.toSeqDom p (octant q)) p T (U.toConfig.cast D.size_eq_N0) v A := by
  classical
  obtain ⟨m₀, c, B', hc, hB', H⟩ := exists_isBoxFrame_siteBox (G := G) hG hL
  refine ⟨m₀, c, B' (1 / 2), hc, hB' _, ?_⟩
  intro C hCL hM R _ D p hp1 hpk hp q y hy α hα hαc U hplaq hcur T hT hT1
  obtain ⟨v, A, hF⟩ := H C hCL hM hp1 hpk y (r₁ := 2 * (C.M * C.L ^ p)) (Nat.mul_le_mul_right _ (by norm_num)) hα hαc hplaq hcur (1 / 2) (by norm_num) (by norm_num)
  have hT0 : 0 ≤ T := (mul_nonneg (hB' _) (by positivity)).trans hT
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = siteBox y (2 * (C.M * C.L ^ p) + 2) := ⟨_, rfl⟩
  rw [← hΛ] at hF
  have hsp : sp D.toSeqDom.L D.toSeqDom.k p = C.spacing p := C.toScales.sp_eq_spacing p
  have haC : aC D.toSeqDom = (C.spacing 0 : ℂ) := D.aC_toSeqDom
  -- the cubes about the corner lie in the box
  have hnear : ∀ x : Site C.size, (stepGrid D.toSeqDom hp).cubeOf (x.cast D.size_eq_N0) ∈ octant q → dinf x y ≤ 2 * (C.M * C.L ^ p) := fun x hx => by
    have h1 := near_of_mem_octant hx hy
    rw [cubeOf_stepGrid D (Nat.le_of_succ_le hpk) x, cubeOf_stepGrid D (Nat.le_of_succ_le hpk) y] at h1
    exact (CubeGrid.dinf_lt_of_near (g := C.pi p (Nat.le_of_succ_le hpk)) h1).le.trans_eq (by rw [CubeSystem.pi_side])
  have hmem : ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ fineSet D.toSeqDom (gset D.toSeqDom p (octant q)) → dinf x y ≤ 2 * (C.M * C.L ^ p) := fun x hx => hnear x ((ef_mem_gset_iff hp).1 hx)
  have hΛm : ∀ x : Site C.size, dinf x y ≤ 2 * (C.M * C.L ^ p) → x ∈ Λ := fun x hx => hΛ ▸ mem_siteBox.2 (hx.trans (Nat.le_add_right _ _))
  have hinner : ∀ x : Site C.size, dinf x y ≤ 2 * (C.M * C.L ^ p) → IsInnerSite Λ x := fun x hx =>
    isInnerSite_of_forall_dinf_le (x := y) (r := 2 * (C.M * C.L ^ p)) (fun z hz => hΛ ▸ mem_siteBox.2 (by rwa [dinf_comm] at hz)) (by rwa [dinf_comm])
  -- the gauge and the form, cut to the box
  obtain ⟨v', hv'⟩ : ∃ v' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, v' = fun x => if x ∈ Λ then v x else 1 := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N C.size, A' = fun μ x => if (μ, x) ∈ bondsIn Λ then A μ x else 0 := ⟨_, rfl⟩
  have hvm : ∀ x, v' x ∈ G.carrier := fun x => by
    rw [hv']
    dsimp only
    split_ifs with h
    exacts [hF.gauge_mem x h, G.carrier.one_mem]
  have hAm : ∀ μ x, A' μ x ∈ G.lie := fun μ x => by
    rw [hA']
    dsimp only
    split_ifs with h
    exacts [hF.form_mem _ h, G.zero_mem_lie]
  have hve : ∀ x ∈ Λ, v' x = v x := fun x hx => by
    rw [hv']
    exact ite_eq_left hx
  have hAe : ∀ μ x, x ∈ Λ → x + unit _ μ ∈ Λ → A' μ x = A μ x := fun μ x hx hx' => by
    rw [hA']
    exact ite_eq_left (mem_bondsIn.2 ⟨hx, hx'⟩)
  refine ⟨fun x => v' (x.cast D.size_eq_N0.symm), fun μ x => A' μ (x.cast D.size_eq_N0.symm), ⟨fun μ x => ?_, fun x => hvm _, fun μ x => hAm _ _, fun μ x hx => ?_, fun μ x hx => ?_, fun μ ν x hx => ?_, hT0, hT1⟩⟩
  · rw [Config.cast_apply_eq]
    exact (U μ _).2
  · obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    obtain ⟨h1, h2⟩ := hx
    rw [← Site.cast_add_unit] at h2
    have k1 := hΛm z (hmem z h1)
    have k2 := hΛm _ (hmem _ h2)
    have h3 := hF.gauge_eq (μ, z) (mem_bondsIn.2 ⟨k1, k2⟩)
    rw [Config.gauge, ← Site.cast_add_unit, Site.cast_symm_cast, Site.cast_symm_cast, Config.cast_apply_cast, hve z k1, hve _ k2, hAe μ z k1 k2, haC, ← mul_smul]
    exact h3
  · obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    obtain ⟨h1, h2⟩ := hx
    rw [← Site.cast_add_unit] at h2
    have k1 := hΛm z (hmem z h1)
    have k2 := hΛm _ (hmem _ h2)
    rw [Site.cast_symm_cast, hAe μ z k1 k2, hsp]
    exact (hF.norm_le (μ, z) (mem_bondsIn.2 ⟨k1, k2⟩)).trans hT
  · obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    obtain ⟨h1, h2, h3, h4⟩ := hx
    rw [← Site.cast_add_unit] at h2 h3
    rw [← Site.cast_add_unit, ← Site.cast_add_unit] at h4
    have k1 := hmem z h1
    have k2 := hΛm _ (hmem _ h2)
    have k3 := hΛm _ (hmem _ h3)
    have k4 := hΛm _ (hmem _ h4)
    have h5 := hF.unitNorm_le z (hinner z k1)
    rw [unitNorm] at h5
    have h6 : ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) z‖ ≤ ‖fun i => Transports.gradU (C.spacing 0 : ℂ) 1 A i z‖ := norm_le_pi_norm (fun i => Transports.gradU (C.spacing 0 : ℂ) 1 A i z) (μ, ν)
    have h7 : 0 ≤ C.spacing p * ‖fun μ => A μ z‖ := by
      have := C.spacing_pos p
      positivity
    have h8 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (C.spacing p))
    have h9 : dF D.toSeqDom (fun μ x => A' μ (x.cast D.size_eq_N0.symm)) μ ν (z.cast D.size_eq_N0) = Dfw (C.spacing 0 : ℂ) 1 μ (A ν) z := by
      rw [dF, ← Site.cast_add_unit, Site.cast_symm_cast, Site.cast_symm_cast, hAe ν z (hΛm z k1) k3, hAe ν _ k2 k4, haC, Dfw]
      simp [Ad]
    rw [h9, hsp]
    linarith only [h5, h7, h8, hT]

omit [NeZero N] in
/-- **The extent of a domain which is small against the cubes of `π_p`**: its enlargement lies within `Ma_p` of the centre of each of its cubes. -/
theorem dinf_centre_le_of_small {S : SeqDom} {p : ℕ} {hp : p ≤ S.k} (hL : 3 ≤ S.L) (i : FinerIdx hp) (hi : IsConn i.2) (h1i : 1 ≤ (i.1 : ℕ)) (hjp : (i.1 : ℕ) < p)
    (hc₃ : finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (p - i.1)) {b : (FinerIdx.grid hp i.1).Idx} (hb : b ∈ i.2) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S i.dom) :
    dinf ((FinerIdx.grid hp i.1).centre b) x ≤ S.L ^ S.mM * S.L ^ p := by
  have hjk : (i.1 : ℕ) ≤ S.k := hjp.le.trans hp
  obtain ⟨g, hg⟩ : ∃ g, g = stepGrid S hjk := ⟨_, rfl⟩
  have hs : 3 ≤ (stepGrid S hjk).side := hL.trans (Nat.le_self_pow (by omega) S.L)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hb3 : b ∈ enlargeIter 3 i.2 := subset_enlargeIter 3 i.2 hb
  have h1 := d1_centre_le (g := stepGrid S hjk) hs (hi.enlargeIter 3) hb3 (i.mem_dom_iff.1 hx)
  have h2 := i.card_enlarge_le hi
  have hd := i.size_nonneg
  have h3 : ((stepGrid S hjk).side : ℝ) * (#(enlargeIter 3 i.2) + 2) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ p := by
    have e1 : ((stepGrid S hjk).side : ℝ) = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (i.1 : ℕ) := side_eq hjk
    have h4 : (S.L : ℝ) ^ (p - i.1) * (S.L : ℝ) ^ (i.1 : ℕ) = (S.L : ℝ) ^ p := by rw [← pow_add, Nat.sub_add_cancel hjp.le]
    have h5 : (#(enlargeIter 3 i.2) : ℝ) + 2 ≤ 2 ^ 22 * (1 + i.size) := by linarith only [h2, hd]
    have h6 : 0 ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (i.1 : ℕ) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    have h8 := mul_le_mul_of_nonneg_right hc₃ (pow_pos hL0 (i.1 : ℕ)).le
    rw [mul_assoc ((S.L : ℝ) ^ S.mM / 2), h4, finerLam] at h8
    have h9 : 0 ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ p := by positivity
    rw [e1]
    linarith only [h7, h8, h9]
  have h4 : (stepGrid S hjk).side * (#(enlargeIter 3 i.2) + 2) ≤ S.L ^ S.mM * S.L ^ p := by exact_mod_cast h3
  refine (dinf_le_d1 _ _).trans (h1.trans (le_trans ?_ h4))
  have h5 : 1 ≤ (stepGrid S hjk).side := by omega
  rw [mul_add, mul_add]
  omega

/-- **A term of a finer scale at a field which is regular near a cube of its domain** (Core `prop:lower-scale-chain`, "The second family"): the term is bounded with its value at the trivial pair by `ϱ (1 + d_j(X))⁴ L^{-4(p-j)}` times a constant
in which the bounds of the field and the radii of the term enter through `finerConst`. -/
theorem exists_norm_finer_real_sub_le (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c Bt : ℝ), 0 < c ∧ 0 ≤ Bt ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {p : ℕ}, p + 1 ≤ C.k →
      ∀ (hp : p ≤ D.toSeqDom.k) {i : FinerIdx hp}, IsConn i.2 → 1 ≤ (i.1 : ℕ) → ∀ (hjp : (i.1 : ℕ) < p) {b : (C.pi i.1 (hjp.le.trans hp)).Idx}, b ∈ i.2 →
      ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size},
      (∀ q ∈ plaquettesIn (siteBox ((C.pi i.1 (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))), (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) →
      (∀ b' ∈ innerBondsIn (siteBox ((C.pi i.1 (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))), ‖current (C.spacing 0 : ℂ) hG U.toConfig b'.1 b'.2‖ ≤ α / C.spacing p ^ 3) →
      ∀ {T : ℝ}, 0 < T → Bt * (C.M * α) ≤ T → α ≤ T → T ≤ 1 / 64 → ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → ∀ {w₀ : QWeights} {Λ : ℝ}, 0 ≤ Λ → w₀.Le N Λ →
      ∀ {𝔇 : Set (Config N (SequenceAverages.N0 D.toSeqDom) × Form1 N (SequenceAverages.N0 D.toSeqDom))} {f : Config N (SequenceAverages.N0 D.toSeqDom) × Form1 N (SequenceAverages.N0 D.toSeqDom) → ℂ} {ϱ : ℝ},
      TrivTerm hG i.dom i.1 β w₀ 𝔇 f ϱ → (U.toConfig.cast D.size_eq_N0, current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0)) ∈ 𝔇 →
      ‖f (U.toConfig.cast D.size_eq_N0, current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0))‖ ≤ ϱ →
      ‖f (U.toConfig.cast D.size_eq_N0, current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0)) - f (1, 0)‖ ≤
        ϱ * ((1 + i.size) ^ 4 / ((C.L : ℝ) ^ (p - i.1)) ^ 4 * finerConst Λ (finerLam D.toSeqDom) T ((C.M : ℝ) / 2)) := by
  classical
  obtain ⟨m₀, c, Bt, hc, hBt, H⟩ := exists_gaugeOn_octant_siteBox (N := N) hG hL
  refine ⟨m₀, c, Bt, hc, hBt, ?_⟩
  intro C hCL hM R _ D p hpk hp i hi h1i hjp b hb α hα hαc U hplaq hcur T hT0 hT hαT hT1 β hβ0 hβ1 w₀ Λ hΛ hw₀ 𝔇 f ϱ hf hmem hbd
  have hCM : ((C.M : ℕ) : ℝ) = (D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM := by
    rw [CubeSystem.M]
    exact Nat.cast_pow _ _
  have hL3 : 3 ≤ D.toSeqDom.L := (by omega : 3 ≤ C.L)
  have hsp : sp D.toSeqDom.L D.toSeqDom.k p = C.spacing p := C.toScales.sp_eq_spacing p
  have haC : aC D.toSeqDom = (C.spacing 0 : ℂ) := D.aC_toSeqDom
  rw [hCM]
  refine hf.norm_real_sub_le hi h1i hL3 hjp hsimple hβ0 hβ1 hΛ hw₀ hT0 (hT1.trans (by norm_num)) (fun k3 => ?_) hmem hbd
  -- the points of the domain
  have hdc : ∀ {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') (x y : Site m), dinf (x.cast e) (y.cast e) = dinf x y := fun e x y => by
    subst e
    rfl
  have hext : ∀ z : Site C.size, z.cast D.size_eq_N0 ∈ fineSet D.toSeqDom i.dom → dinf ((C.pi i.1 (hjp.le.trans hp)).centre b) z ≤ C.M * C.L ^ p := fun z hz => by
    have h1 := dinf_centre_le_of_small hL3 i hi h1i hjp k3 hb hz
    have h2 : (FinerIdx.grid hp i.1).centre b = ((C.pi i.1 (hjp.le.trans hp)).centre b).cast D.size_eq_N0 := CubeGrid.centre_cast (g := C.pi i.1 (hjp.le.trans hp)) (g' := FinerIdx.grid hp i.1) D.size_eq_N0 rfl rfl b
    rw [h2, hdc] at h1
    exact h1
  refine ⟨fun q hq => ?_, fun μ x hx => ?_⟩
  · obtain ⟨x, hx, hxq⟩ := hq
    obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    have hbox : siteBox z (12 * (C.M * C.L ^ p)) ⊆ siteBox ((C.pi i.1 (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p)) := fun w hw => by
      have h1 := hext z hx
      have h2 := mem_siteBox.1 hw
      have h3 := dinf_triangle w z ((C.pi i.1 (hjp.le.trans hp)).centre b)
      rw [dinf_comm z] at h3
      exact mem_siteBox.2 (by omega)
    exact H C hCL hM D (by omega) hpk hp q hxq hα hαc (fun q hq => hplaq q (plaquettesIn_mono hbox hq)) (fun b' hb' => hcur b' (innerBondsIn_mono hbox hb')) hT hT1
  · obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    have hset : fineSet D.toSeqDom i.dom ⊆ {x | x.cast D.size_eq_N0.symm ∈ siteBox ((C.pi i.1 (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))} := fun x hx => by
      obtain ⟨w, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      have h1 := hext w hx
      rw [dinf_comm] at h1
      rw [Set.mem_setOf_eq, Site.cast_symm_cast]
      exact mem_siteBox.2 (by omega)
    have hmono : ∀ {ν : Fin 4} {x}, LatticePaths.PlaqIn (fineSet D.toSeqDom i.dom) μ ν x → LatticePaths.PlaqIn {x | x.cast D.size_eq_N0.symm ∈ siteBox ((C.pi i.1 (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))} μ ν x :=
      fun h => ⟨hset h.1, hset h.2.1, hset h.2.2.1, hset h.2.2.2⟩
    have h1 := DomainSeq.mem_innerBondsIn_of_isInteriorBond (D := D) (X := siteBox ((C.pi i.1 (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))) ⟨⟨hset hx.1.1, hset hx.1.2⟩, fun ν hν => ⟨hmono (hx.2 ν hν).1, hmono (hx.2 ν hν).2⟩⟩
    rw [Site.cast_symm_cast] at h1
    have h2 := hcur _ h1
    have hap := C.spacing_pos p
    rw [le_div_iff₀ (by positivity)] at h2
    rw [hsp, haC, ← form1_cast_current, Form1.cast_apply_eq, Site.cast_symm_cast, mul_comm]
    exact h2.trans hαT

end CoreLean.WilsonLoop

end
