module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.LinkRealAverages

/-!
# A link of the chain over a holomorphic family

Core, `def:chain-pair`(iii)–(v), `prop:chain-membership`(iii): a link has given data on its inner bonds and the averages of the gauged move of the configuration before it on its outer bonds.  If these data, the form, and the configuration are holomorphic along the segment from `-i` to `i` and real at the real parameters near zero, then so is the configuration of the link,
with its averages.

## Main statements

* `DomainSeq.exists_analytic_averages`: the averages of the configuration before a link.
* `MinimiserConstants.IsMinimalOrbit.exists_analytic_linkMinimiser`: **the configuration of a link over a family**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceAverages SequenceIndex AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

omit [NeZero N] in
/-- The conditions for the vanishing form in a unit `L` times as large, with a constant smaller by `(L + 1)²`. -/
theorem IsComplexMoveOn.succ (hG : G.LieInput) {S : Scales} {q : ℝ} (hq : 0 ≤ q) {i : ℕ} {T : Finset (Site S.size)} {U : GField G S.size} {A H : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : Config N S.size}
    (h : IsComplexMoveOn G (q / (S.L + 1) ^ 2) (q / (S.L + 1) ^ 2) (S.spacing i) T U A H k W) : IsComplexMoveOn G q q (S.spacing (i + 1)) T U A 0 k W := by
  have hL : (0 : ℝ) < S.L := Nat.cast_pos.2 S.L_pos
  have ha := S.spacing_pos i
  have h₁ : (S.L : ℝ) * (q / (S.L + 1) ^ 2) ≤ q := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hL]) hq
  refine ⟨fun p hp ↦ (h.plaq_le p hp).trans ?_, h.eqOn, fun d hd ↦ ⟨(h.base_le d hd).1, ?_⟩, fun d _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, ?_⟩, h.gauge_mem, h.gauge_le⟩
  · rw [S.spacing_succ, div_pow, div_pow, mul_pow, div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : (S.L : ℝ) ^ 2 ≤ (S.L + 1) ^ 2 := pow_le_pow_left₀ hL.le (by linarith only) 2
    have h₃ : 0 ≤ q * S.spacing 0 ^ 2 * S.spacing i ^ 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left h₂ h₃]
  · rw [S.spacing_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.base_le d hd).2 hL.le).trans h₁
  · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
    exact hq

/-- **The averages of the configuration before a link over a family** (Core, `prop:chain-membership`(iii), `lem:average-domain`): there is `ρ > 0`, depending on `G` and `L` only, such that for a family `IsFamilyMoveOn` with the constant `ρ` the averages `M^i(W(z))` at the bonds which meet `Ω_i` and whose blocks lie in `T` are holomorphic on the segment and have
values in `G` at the real `z` near zero. -/
theorem DomainSeq.exists_analytic_averages (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e → ∀ {T : Finset (Site S.size)} {U₀ : GField G S.size} {A H : ℂ → Form1 N S.size} {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : ℂ → Config N S.size},
      D.IsFamilyMoveOn G ρ T U₀ A H k W →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ T → AnalyticAt ℂ (fun z ↦ (S.complexAverages (W z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ T → S.complexAverages (W x) i b.1 b.2 ∈ G.carrier := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨ρ₁, hρ₁, hav⟩ := DomainSeq.exists_analyticAt_complexAverage_moveC (N := N) hG L
  obtain ⟨c₂, hc₂, hreal⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  obtain ⟨q, hq⟩ : ∃ q, q = min ρ₁ c₂ := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  refine ⟨q / (L + 1) ^ 2, by positivity, ?_⟩
  intro S hS hmT e he R _ D hRM T U₀ A H k W h
  subst hS
  have hle : q / ((S.L : ℝ) + 1) ^ 2 ≤ q := div_le_self hq₀.le (one_le_pow₀ (by linarith only [(Nat.cast_nonneg S.L : (0 : ℝ) ≤ S.L)]))
  have hh : S.blockRadius = S.L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have hsub {l : ℕ} (hi : l + 1 ≤ S.k) {b : Fin 4 × Site (S.cellNum (l + 1))} (hb : b ∈ S.bondsMeeting (l + 1) hi (D.Ω (l + 1))) (hbT : S.bondCells hi b ⊆ T) : S.bondCells hi b ⊆ T ∩ D.Ω l :=
    Finset.subset_inter hbT (D.bondCells_subset_Ω_of_mem_bondsMeeting hRM hi le_rfl hb)
  refine ⟨fun y hy i hi b hb hbT ↦ ?_, ?_⟩
  · have hmv : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), IsComplexMoveOn G ρ₁ ρ₁ (S.spacing i) (S.bondCells hi b) U₀ (A z) 0 (k z) (W z) := by
      filter_upwards [h.isComplexMoveOn y hy] with z hz
      have hq₁ : q ≤ ρ₁ := hq ▸ min_le_left _ _
      cases i with
      | zero =>
        have h₁ := (hz 0 hi).mono (T' := S.bondCells hi b) (Finset.subset_inter hbT (by rw [D.Ω_zero]; exact Finset.subset_univ _)) (hle.trans hq₁) (hle.trans hq₁)
        exact { h₁ with form_le := fun d _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hρ₁.le⟩ }
      | succ l => exact ((hz l (Nat.le_of_succ_le hi)).succ hG hq₀.le).mono (hsub hi hb hbT) hq₁ hq₁
    refine (hav rfl hmT hmv (fun d hd ↦ ⟨h.analyticAt_base y hy d (bondsIn_mono hbT hd), analyticAt_const⟩) fun x hx ↦ h.analyticAt_gauge y hy x (hbT hx)).congr (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [smul_zero, moveC_zero, Scales.complexAverages_of_le _ hi]
  · filter_upwards [h.real] with x ⟨U', hU', hp⟩ i hi b hb hbT
    have hq₂ : q ≤ c₂ := hq ▸ min_le_right _ _
    have hplaq : S.PlaqLeOnBlocks hi b U' q := (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hq₀.le).2 fun p hp' ↦ by
      cases i with
      | zero => exact (hp 0 hi p (plaquettesIn_mono (Finset.subset_inter hbT (by rw [D.Ω_zero]; exact Finset.subset_univ _)) hp')).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
      | succ l =>
        have h₁ : IsComplexMoveOn G (q / (S.L + 1) ^ 2) (q / (S.L + 1) ^ 2) (S.spacing l) (T ∩ D.Ω l) U' 0 0 1 U'.toConfig := by
          refine ⟨hp l (Nat.le_of_succ_le hi), fun d _ ↦ ?_, fun d _ ↦ ?_, fun d _ ↦ ?_, fun _ _ ↦ one_mem _, fun _ _ X ↦ ?_⟩
          · rw [smul_zero, moveC_zero, Config.gauge_one]
          · exact ⟨(G.lieCSubmodule hG).zero_mem, by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity⟩
          · exact ⟨(G.lieCSubmodule hG).zero_mem, by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity⟩
          · rw [Pi.one_apply, inv_one, Ad_one]
            exact ⟨by linarith only [norm_nonneg X], by linarith only [norm_nonneg X]⟩
        exact (h₁.succ hG hq₀.le).plaq_le p (plaquettesIn_mono (hsub hi hb hbT) hp')
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr (fun d hd ↦ hU' d (bondsIn_mono hbT hd)), ← hreal hh hq₀.le hq₂ hplaq]
    exact Subtype.property _

/-- **The configuration of a link over a family** (Core, `def:chain-pair`(iii)–(v), `prop:chain-membership`(iii)): there are `c > 0`, `ϱ`, `C`, and `ρ > 0`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let `Z` be the centre at regular data with the constant `0 < ε ≤ c` for a sequence `D` and a support `W`,
and let the data of the link of the sequence `D₀` be moves of these data by at most `η ≤ ε/18` on the segment from `-i` to `i`.  Let the inner data be holomorphic on the segment, and real at the real `z` near zero.  Let the configuration before the link be a family
`IsFamilyMoveOn` on a union `T` of blocks of `D₀` which contains the blocks of the outer bonds.  Then the configuration of the link has the properties of
`exists_analytic_centredMinimiser`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_analytic_linkMinimiser [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ C ρ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < ρ ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {e₀ : ℕ} {he₀ : e₀ ≤ S.mT} {R₀ : ℕ} [NeZero R₀] {D₀ : DomainSeq S e₀ he₀ R₀} {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 < ε → ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → ∀ {η : ℝ}, 0 ≤ η → 18 * η ≤ ε →
      ∀ {V : ℂ → ComplexData N S} {H : ℂ → Form1 N S.size} {W₀ : ℂ → Config N S.size}, letI U := fun z ↦ D₀.linkMinimiser D hG W.sites Z (V z) (H z) (W₀ z)
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (D₀.linkData (V (y * Complex.I)) (H (y * Complex.I)) (W₀ (y * Complex.I)) i)) →
      -- the inner bonds
      (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, b ∈ D₀.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, b ∈ D₀.layerBonds i hi → V x i b.1 b.2 ∈ G.carrier) →
      -- the outer bonds
      ∀ {T : Finset (Site S.size)}, D₀.IsBlockUnion T → (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, b ∉ D₀.layerBonds i hi → S.bondCells hi b ⊆ T ∩ D₀.Ω i) →
      ∀ {U₀ : GField G S.size} {A : ℂ → Form1 N S.size} {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, D₀.IsFamilyMoveOn G ρ T U₀ A H k W₀ →
      ((∀ y ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn W.sites, AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn W.sites, U x b.1 b.2 ∈ G.carrier) ∧
        (∀ y ∈ Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → AnalyticAt ℂ (fun z ↦ (S.complexAverages (U z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → S.complexAverages (U x) i b.1 b.2 ∈ G.carrier) ∧
        ∃ (F : ℂ → Form1 N S.size) (w : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ᶠ x : ℝ in 𝓝 0, (∀ μ z, F x μ z ∈ G.lie) ∧ ∀ z, w x z ∈ G.carrier) ∧ ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
          (∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), D.IsSmoothLayerMove G W.sites Z.field.toConfig (fun _ ↦ C * ε) (F z) (w z) (U z) := by
  obtain ⟨c, ϱ, C, hc, hC, hmain⟩ := hK.exists_analytic_centredMinimiser hS
  obtain ⟨ρ₁, hρ₁, hav⟩ := DomainSeq.exists_analyticAt_complexAverage_gaugedMove (N := N) hG L
  obtain ⟨c₂, K₂, hc₂, _, hreal⟩ := DomainSeq.exists_complexAverage_gaugedMove_real hr hG L
  refine ⟨c, ϱ, C, min ρ₁ c₂, hc, hC, by positivity, ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR e₀ he₀ R₀ _ D₀ heM₁ W ε hε hεc V₀ Z hV₀ hZ η hη hηε V H W₀ hmove hin hinr T hT hout U₀ A k h
  have hρ : 0 ≤ min ρ₁ c₂ := by positivity
  refine hmain hmT hD hϱ hM hR W hε hεc hV₀ hZ hη hηε (V := fun z ↦ D₀.linkData (V z) (H z) (W₀ z)) hmove (fun y hy i hi b hb ↦ ?_) ?_
  · by_cases hb₀ : b ∈ D₀.layerBonds i hi
    · exact (hin y hy i hi b hb hb₀).congr (.of_forall fun z ↦ by beta_reduce; rw [DomainSeq.linkData_of_mem hi hb₀])
    have hbT := hout i hi b hb hb₀
    have hmv := h.isComplexMoveOn y hy
    have hcT (x) (hx : x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1)) : x ∈ T := by
      rcases hx with rfl | rfl
      exacts [(Finset.mem_inter.1 (hbT (S.centre_mem_bondCells_left hi b))).1, (Finset.mem_inter.1 (hbT (S.centre_mem_bondCells_right hi b))).1]
    refine (hav hD.L_eq hmT D₀ (b := b) (hmv.mono fun z hz ↦ (hz i hi).mono hbT (min_le_left _ _) (min_le_left _ _)) (fun x hx ↦ hmv.mono fun z hz ↦ (hz _ (D₀.toDomSeq.sc_le x)).mono (Finset.subset_inter (hT x (hcT x hx)) (D₀.isUnion_cells _ x (D₀.toDomSeq.mem_sc x))) (min_le_left _ _) (min_le_left _ _))
      (hbT.trans Finset.inter_subset_left) (fun x hx ↦ hT x (hcT x hx)) (fun d hd ↦ ⟨h.analyticAt_base y hy d hd, h.analyticAt_form y hy d hd⟩) (h.analyticAt_gauge y hy)).congr (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [DomainSeq.linkData_of_notMem hi hb₀]
  · filter_upwards [hinr, h.real, h.form_mem] with x h₁ ⟨U', hU', hp⟩ hH i hi b hb
    by_cases hb₀ : b ∈ D₀.layerBonds i hi
    · rw [DomainSeq.linkData_of_mem hi hb₀]
      exact h₁ i hi b hb hb₀
    have hbT := hout i hi b hb hb₀
    obtain ⟨g, hg, -⟩ := hreal hD.L_eq hmT hT hρ (min_le_right _ _) hp hU' hρ (min_le_right _ _) hH (hj := hi) (hbT.trans Finset.inter_subset_left) (hbT.trans Finset.inter_subset_right)
    rw [DomainSeq.linkData_of_notMem hi hb₀, hg]
    exact g.2

end CoreLean.WilsonLoop

end
