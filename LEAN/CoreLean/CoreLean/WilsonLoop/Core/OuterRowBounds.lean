module

public import CoreLean.WilsonLoop.Core.OuterRowAverages
public import CoreLean.WilsonLoop.Core.OuterRowGauges

/-!
# The averages of the second and the third configuration of an operation

Core, the proof of `prop:third-configuration`: the averages of the two configurations on the bonds of the common sequence differ by rows, in one gauge which is `1` outside the components.

* `forSmall_rowBounds`: the rows are at most `OperationFamily.rowBound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom AverageHolo Finset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages of the second and the third configuration at a point** (Core, `prop:third-configuration`, `prop:chain-excess`): the statement of `forSmall_rowBounds` at every point whose links are close to the real centre, so at the members and at the centre. -/
theorem forSmall_rowBounds_point [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) (hβb : OperationConstants.IsBoundaryFree β) : ∃ ϑ D : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsClose (ϑ K) → V.HasThirdBound →
    ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ (open scoped Classical in if x ∈ S.ξ.region then if S.common.toDomSeq.sc x = S.old then β K * S.Φ.ρ.ρ₀ S.old + D K * a.ε n else D K * (a.ε n + S.Φ.ρ.ρ₀ n) else 0) ∧ g x = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, ∃ Y ∈ G.lieC, ‖Y‖ ≤ S.rowBound (β K) (D K) ((C.cells i hi).centre b.2) ∧
        C.complexAverages V.config₁ i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages V.config₂).gauge (S.common.cellGauge g) i b.1 b.2 := by
  classical
  -- the constants
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (4 * 2 * B.L) * 4 := ⟨_, rfl⟩
  have hE₁ : 1 ≤ E := by
    have h : 1 ≤ Real.exp (4 * 2 * (B.L : ℝ)) := Real.one_le_exp (by positivity)
    linarith only [h, hE]
  have hE₀ : 0 < E := one_pos.trans_le hE₁
  have hLL : (28 : ℝ) ≤ B.L := by exact_mod_cast B.hL
  have hL₀ : (0 : ℝ) < B.L := by linarith only [hLL]
  obtain ⟨βs, hβs⟩ : ∃ βs : OperationConstants G B → ℝ, ∀ K, βs K = β K / (200 * (B.L * E)) := ⟨_, fun _ ↦ rfl⟩
  have hβs₀ (K : OperationConstants G B) : 0 < βs K := by
    rw [hβs]
    exact div_pos (hβ K) (by positivity)
  obtain ⟨ϑt, Dt, hϑt, hDt, Ht⟩ := forSmall_stageGauge_point B hβs₀
  obtain ⟨ϑu, Du, hϑu, hDu, Hu⟩ := forSmall_surfaceGauge_point B hβs₀
  obtain ⟨ϑb, hϑb, Hb⟩ := forSmall_boundaryRows_point B hβ hβb
  obtain ⟨ϑa, hϑa, Ha⟩ := forSmall_averages_eq_point B
  obtain ⟨D, hD⟩ : ∃ D : OperationConstants G B → ℝ, ∀ K, D K = 200 * (B.L * E) * (Dt K + Du K + K.Cς + βs K + 1) := ⟨_, fun _ ↦ rfl⟩
  have hD₀ (K : OperationConstants G B) : 0 < D K := by
    have h₁ := hDt K
    have h₂ := hDu K
    have h₃ : 0 ≤ K.Cς := K.hCς
    have h₄ := hβs₀ K
    rw [hD]
    positivity
  have hC₁ (K : OperationConstants G B) : 0 < K.Cς + 1 := by linarith only [(K.hCς : 0 ≤ K.Cς)]
  refine ⟨fun K ↦ min (min (ϑt K) (ϑu K)) (min (ϑb K) (ϑa K)), D, fun K ↦ lt_min (lt_min (hϑt K) (hϑu K)) (lt_min (hϑb K) (hϑa K)), hD₀, (((Ht.and Hu).and (Hb.and Ha)).and (((forSmall_labelProfile_le B).and (forSmall_threshold_pos B)).and ((forSmall_sizes B (δ := fun K ↦ 1 / (1000000 * D K)) fun K ↦ div_pos one_pos (mul_pos (by norm_num) (hD₀ K))).and
    ((forSmall_layerRatio B (τ := fun K ↦ βs K / (K.Cς + 1)) fun K ↦ div_pos (hβs₀ K) (hC₁ K)).and (forSmall_radiusMono B))))).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨⟨Ht, Hu⟩, Hb, Hav⟩, ⟨hpr, hε₀⟩, ⟨_, hεδ, hρδ⟩, Hlay, hmono⟩ L V hpt hV hcl h3
  obtain ⟨gC, hgC, hgC', hrowC⟩ := Ht L V hpt hV (hcl.mono ((min_le_left _ _).trans (min_le_left _ _))).toIsCloseSecond
  obtain ⟨gs, hgs, hrows⟩ := Hu L V hpt hV (hcl.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have hbdr := Hb V (hcl.mono ((min_le_right _ _).trans (min_le_left _ _))) h3
  obtain ⟨hav₁, hav₂⟩ := Hav L V hpt (hcl.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have hltn : S.old < n := S.lt
  have hnk : n ≤ C.k := S.ℓ.ord_le
  have hCL : C.L = B.L := S.hCL
  have hρ₀ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg
  have hCς : 0 ≤ K.Cς := K.hCς
  have hβ₀ := hβs₀ K
  have hDt₀ := hDt K
  have hDu₀ := hDu K
  have hDK := hD₀ K
  -- the profile
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun j ↦ 2⁻¹ ^ (n - j) * S.Φ.ρ.ρ₀ j := ⟨_, rfl⟩
  have hP₀ (j : ℕ) : 0 ≤ P j := hP ▸ mul_nonneg (by positivity) (hρ₀ j)
  have hPρ (j : ℕ) : P j ≤ S.Φ.ρ.ρ₀ j := hP ▸ mul_le_of_le_one_left (hρ₀ j) (pow_le_one₀ (by norm_num) (by norm_num))
  have hPm {i j : ℕ} (h : i ≤ j) : P i ≤ P j := by
    rw [hP]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (hmono i j h) (hρ₀ i) (by positivity)
  have hprP (x : Site C.size) : S.labelProfile x = P (S.ℓ.toDomainSeq.toDomSeq.sc x) := by rw [hP]; rfl
  have hsc (x : Site C.size) : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ n := S.ℓ.sc_le x
  have hpr₀ (x : Site C.size) : 0 ≤ S.labelProfile x := (hprP x).symm ▸ hP₀ _
  have hprn (x : Site C.size) : S.labelProfile x ≤ S.Φ.ρ.ρ₀ n := by
    rw [hprP]
    exact (hPρ _).trans (hmono _ _ (hsc x))
  have hpr' : ∀ x z : Site C.size, dinf x z ≤ 2 * C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x ∨ dinf z x ≤ 2 * C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc z → S.labelProfile z ≤ E * S.labelProfile x := by rw [hE]; exact hpr
  -- the large constant
  have hbig {x : ℝ} (hx : 0 ≤ x) : 200 * (B.L * (Dt K * x + Du K * x + K.Cς * x + βs K * (E * x))) ≤ D K * x := by
    have h₁ : 0 ≤ Dt K * x + Du K * x + K.Cς * x := by positivity
    have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₁ hE₁) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hL₀.le)
    have h₃ : 0 ≤ 200 * B.L * (E * x) := by positivity
    have e : D K * x = 200 * B.L * (E * (Dt K * x + Du K * x + K.Cς * x)) + 200 * (B.L * (βs K * (E * x))) + 200 * B.L * (E * x) := by
      rw [hD]
      ring
    rw [e]
    linarith only [h₂, h₃]
  have hβK (x : ℝ) : β K * x = 200 * (B.L * (βs K * (E * x))) := by
    rw [hβs]
    field_simp
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = a.ε n := ⟨_, rfl⟩
  rw [← hε] at hε₀ hεδ
  have hε₁ := hε₀.le
  have hsum : D K * (ε + S.Φ.ρ.ρ₀ n) ≤ 1 / 500000 := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hεδ (hρδ n le_rfl).1.2) hDK.le
    refine h₁.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hL28 {x : ℝ} (hx : 0 ≤ x) : 28 * x ≤ B.L * x := mul_le_mul_of_nonneg_right hLL hx
  have hbigε := hbig hε₁
  have hbigρ := hbig (hρ₀ n)
  have p₁ : 0 ≤ Dt K * ε := mul_nonneg hDt₀.le hε₁
  have p₂ : 0 ≤ Du K * ε := mul_nonneg hDu₀.le hε₁
  have p₃ : 0 ≤ K.Cς * ε := mul_nonneg hCς hε₁
  have p₄ : 0 ≤ βs K * (E * ε) := by positivity
  have r₁ : 0 ≤ Dt K * S.Φ.ρ.ρ₀ n := mul_nonneg hDt₀.le (hρ₀ n)
  have r₂ : 0 ≤ Du K * S.Φ.ρ.ρ₀ n := mul_nonneg hDu₀.le (hρ₀ n)
  have r₃ : 0 ≤ K.Cς * S.Φ.ρ.ρ₀ n := mul_nonneg hCς (hρ₀ n)
  have r₄ : 0 ≤ βs K * (E * S.Φ.ρ.ρ₀ n) := mul_nonneg hβ₀.le (mul_nonneg hE₀.le (hρ₀ n))
  have hPn {j : ℕ} (hj : j ≤ n) : βs K * P j ≤ βs K * (E * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left (((hPρ j).trans (hmono j n hj)).trans (le_mul_of_one_le_left (hρ₀ n) hE₁)) hβ₀.le
  have p₁' := hL28 p₁
  have p₂' := hL28 p₂
  have p₃' := hL28 p₃
  have p₄' := hL28 p₄
  have r₁' := hL28 r₁
  have r₂' := hL28 r₂
  have r₃' := hL28 r₃
  have r₄' := hL28 r₄
  -- the bound at the sites next to the old region
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, l₀ = B.L * (βs K * P S.old + Dt K * ε) + (βs K * P S.old + Du K * ε) := ⟨_, rfl⟩
  have q₀ : 0 ≤ βs K * P S.old := mul_nonneg hβ₀.le (hP₀ _)
  have q₁ := hL28 q₀
  have q₂ := mul_le_mul_of_nonneg_left (hPn hltn.le) hL₀.le
  have hl₀₀ : 0 ≤ l₀ := by linarith only [hl₀, q₀, q₁, p₁, p₁', p₂]
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℝ, l₁ = Dt K * (ε + S.Φ.ρ.ρ₀ n) + l₀ := ⟨_, rfl⟩
  have hl₁D : l₁ ≤ D K * (ε + S.Φ.ρ.ρ₀ n) := by
    linarith only [hl₁, hl₀, q₁, q₂, hbigε, hbigρ, p₁, p₂, p₃, p₄, r₁, r₂, r₃, r₄, p₁', p₂', p₃', p₄', r₁', r₂', r₃', r₄', hPn hltn.le]
  have hl₀₁ : l₀ ≤ l₁ := by linarith only [hl₁, p₁, r₁]
  have hl₁s : l₁ ≤ 1 / 500000 := hl₁D.trans hsum
  -- the geometry of the operation
  have he : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hpst
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi S.n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by rw [hD₁]; exact hg.outerPieceSaturated
  have hY₁₂ : S.D.Y₁ ⊆ S.Y₂ := hD₁.le.trans hD₁₂
  have hregX {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) {x : Site C.size} (hx : x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X) : x ∈ S.ξ.region := S.ξ.mem_region.2 ⟨X, hX, hx⟩
  have hpow : 0 < C.L ^ S.n := pow_pos C.L_pos _
  have hMR : 1 * C.L ^ S.n ≤ C.M * C.R S.n * C.L ^ S.n := Nat.mul_le_mul_right _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have hXnear {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} {v w : Site C.size} (hv : v ∈ S.ℓ.componentInterior X) (hvw : dinf v w ≤ C.L ^ S.n) : w ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := by
    by_contra h
    have h₁ : 1 * (C.M * C.R S.n * C.L ^ S.n) ≤ dinf v w - 1 := distGE_componentInterior X 1 v hv w (mem_compl.2 h)
    omega
  have hboxI {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) : S.ℓ.treatedBox S.ops X ⊆ S.ℓ.componentInterior X := (S.A.h𝒳 X hX).treatedBox_subset_componentInterior (k := 1) (by norm_num)
  have hnearX {q : ℕ} (hq : q ≤ 9) {z : Site C.size} (hzn : z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (q * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) : ∃ X ∈ S.ξ.treated, z ∈ S.ℓ.oldNbhd X S.old 3 ∧ z ∈ S.ℓ.treatedBox S.ops X := by
    obtain ⟨X, hX, hzX⟩ := mem_chainNbhd.1 (S.A.h𝒳.siteNbhd_chainNbhd_subset_chainNbhd S.A.hL S.A.𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ hq) hzn))
    exact ⟨X, hX, hzX, (S.A.h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox hzX⟩
  have hXY {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) {z : Site C.size} (hz : z ∈ S.outerSites) (hzX : z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X) : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := hYX X hX ⟨z, mem_inter.2 ⟨hzX, (mem_inter.1 hz).1⟩⟩
  -- the bonds of the refinement
  have hΩℓ (i : ℕ) : S.common.Ω i ⊆ S.ℓ.toDomainSeq.Ω i := (S.A.h𝒳.commonSeqOn_Ω_subset_labelSeqOn S.A.𝔫.toBoundaryParams S.A.hL i).trans (DomainSeq.localisedSeq_Ω_subset i)
  have hRM : 2 * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he) C.L)
  have hbond (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.common.layerBonds i hi) : i ≤ n ∧ b ∈ C.bondsMeeting i hi (S.ℓ.Ω i) ∧ (∀ v ∈ C.bondCells hi b, i ≤ S.ℓ.toDomainSeq.toDomSeq.sc v + 1) ∧
      (∀ v, v = b.2 ∨ v = b.2 + unit _ b.1 → S.labelProfile ((C.cells i hi).centre v) ≤ E * S.labelProfile ((C.cells i hi).centre b.2)) ∧ P i ≤ E * S.labelProfile ((C.cells i hi).centre b.2) := by
    have h := (DomainSeq.mem_layerBonds _).1 hb
    have hm : b ∈ C.bondsMeeting i hi (S.common.Ω i) := Scales.mem_bondsMeeting.2 h.1
    have hmℓ : b ∈ C.bondsMeeting i hi (S.ℓ.Ω i) := Scales.bondsMeeting_mono (hΩℓ i) hm
    have hd : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have hstep : ∀ v, v = b.2 ∨ v = b.2 + unit _ b.1 → S.labelProfile ((C.cells i hi).centre v) ≤ E * S.labelProfile ((C.cells i hi).centre b.2) := by
      rintro v (rfl | rfl)
      · exact le_mul_of_one_le_left (hpr₀ _) hE₁
      · refine hpr' _ _ ?_
        rcases Scales.mem_bondsMeeting.1 hmℓ with h' | h'
        · exact .inl (hd.trans ((Nat.pow_le_pow_right C.L_pos ((S.ℓ.le_sc_iff).2 h')).trans (Nat.le_mul_of_pos_left _ two_pos)))
        · refine .inr ?_
          rw [dinf_comm]
          exact hd.trans ((Nat.pow_le_pow_right C.L_pos ((S.ℓ.le_sc_iff).2 h')).trans (Nat.le_mul_of_pos_left _ two_pos))
    have hw : ∃ v, (v = b.2 ∨ v = b.2 + unit _ b.1) ∧ (C.cells i hi).centre v ∈ S.ℓ.Ω i := by
      rcases Scales.mem_bondsMeeting.1 hmℓ with h' | h'
      · exact ⟨_, .inl rfl, h'⟩
      · exact ⟨_, .inr rfl, h'⟩
    obtain ⟨v, hv, hvΩ⟩ := hw
    have hiv : i ≤ S.ℓ.toDomainSeq.toDomSeq.sc ((C.cells i hi).centre v) := (S.ℓ.le_sc_iff).2 hvΩ
    refine ⟨hiv.trans (hsc _), hmℓ, fun x hx ↦ ?_, hstep, ((hPm hiv).trans_eq (hprP _).symm).trans (hstep v hv)⟩
    have h₁ : x ∈ S.ℓ.Ω (i - 1) := hΩℓ _ (DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting (D := S.common) hRM hi hm hx)
    have h₂ := (S.ℓ.le_sc_iff).2 h₁
    omega
  -- the numbers of the point
  have I := hpt.input
  obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := I.exists_le
  have hς₀ : 0 ≤ S.ς := by linarith only [h₃₀, h₂₀, hle, S.ht₀, I.base_nonneg]
  have hςρ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
  have hrat (i : ℕ) (hi : i ≤ n) : 0 ≤ C.spacing i / C.spacing n ∧ C.spacing i / C.spacing n ≤ 1 :=
    ⟨div_nonneg (C.spacing_pos i).le (C.spacing_pos n).le, (div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone hi)⟩
  have hPe (j : ℕ) : 2⁻¹ ^ (n - j) * S.Φ.ρ.ρ₀ j = P j := by rw [hP]
  simp only [← hε, hPe] at hgC hgC' hrowC hgs hrows hbdr hav₁ hav₂ ⊢
  -- the data of the components
  have hlab : ∀ X (hX : X ∈ S.ξ.treated), X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁ → ∃ (ZX : S.ℓ.RealCentre S.ops X S.A.𝔫.cubeTest.hG) (V₀ F : ComplexData N C.toScales) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (Af : StageForms N C n S.ops),
      V.args.labelData X = (S.A.h𝒳 X hX).pairLabelData S.A.hL S.A.𝔫 ZX ((S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 (C.complexAverages V.args.config n) V₀ B' F) Af 0 ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL i hi,
        (i < n → G.IsMoveOn {b} 1 (S.ς * (C.spacing i / C.spacing n)) (V₀ i)) ∧ (i = n → V.args.cutReference i b.1 b.2 = V₀ i b.1 b.2) ∧ 0 ≤ S.ς * (C.spacing i / C.spacing n) ∧ B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ K.Cς * ε ∧ S.ς * (C.spacing i / C.spacing n) + K.Cς * ε ≤ 1 / 768 := by
    intro X hX hXc
    have hXY₂ : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := (mem_componentsIn.1 hXc).2.trans hY₁₂
    have hcomp := hpt.component X hX hXY₂
    have hXs' := S.A.h𝒳 X hX
    refine ⟨S.A.centre.label X, S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages V.args.config n), ((S.v Complex.I).f X).old.toComplex, ((S.v Complex.I).f X).box, ((S.v Complex.I).f X).starForms S.ℓ X, hpt.labelData X hX hXY₂, fun i hi b hb ↦ ?_⟩
    have hin : i ≤ n := (hXs'.mem_boxBonds_cases S.A.hL hb).2.1
    have h₁ := mul_le_of_le_one_right hς₀ (hrat i hin).2
    refine ⟨fun h ↦ hcomp.reference_move i hi h b hb, fun h ↦ ?_, mul_nonneg hς₀ (hrat i hin).1, G.lie_subset_lieC (hcomp.box_le i hi b hb).1, ?_, by linarith only [h₁, hςρ, hsum, hbigε, hbigρ, p₁, p₂, p₃, p₄, r₁, r₂, r₃, r₄, p₁', p₂', p₃', p₄', r₁', r₂', r₃', r₄']⟩
    · subst h
      have h₂ := Scales.mem_bondsMeeting.1 ((hXs'.mem_boxBonds S.A.hL).1 hb).2.1
      have h₃ : b ∈ C.bondsMeeting i S.ℓ.ord_le (S.ℓ.treatedBox S.ops X) := Scales.mem_bondsMeeting.2 (h₂.imp (fun h ↦ (mem_sdiff.1 h).1) fun h ↦ (mem_sdiff.1 h).1)
      exact hpt.cutReference X hX hXY₂ b h₃
    · rw [hε]
      exact (hcomp.box_le i hi b hb).2
  -- the bond `b` in the layers of the third link
  have hseq {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ S.common.layerBonds i hi) (hbℓ : b ∈ S.ℓ.toDomainSeq.layerBonds i hi) : b ∈ S.seq.layerBonds i hi := by
    have h₁ := (DomainSeq.mem_layerBonds _).1 hb
    have h₂ := (DomainSeq.mem_layerBonds _).1 hbℓ
    have h₃ := S.A.h𝒳.commonSeqOn_Ω_subset_labelSeqOn S.A.𝔫.toBoundaryParams S.A.hL (Y := S.D.Y₁) i
    exact (DomainSeq.mem_layerBonds _).2 ⟨h₁.1.imp (h₃ ·) (h₃ ·), fun h ↦ h₂.2.1 (DomainSeq.localisedSeq_Ω_subset _ h), fun h ↦ h₂.2.2 (DomainSeq.localisedSeq_Ω_subset _ h)⟩
  -- the bounds of the single kinds of bonds
  obtain ⟨lam, hlam⟩ : ∃ lam : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ, lam = fun i b ↦ if h : i ≤ C.k then if (C.cells i h).centre b.2 ∈ S.ξ.region then B.L * (βs K * (E * S.labelProfile ((C.cells i h).centre b.2)) + Dt K * ε) else 0 else 0 := ⟨_, rfl⟩
  have hlam₁ {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (h : (C.cells i hi).centre b.2 ∈ S.ξ.region) : lam i b = B.L * (βs K * (E * S.labelProfile ((C.cells i hi).centre b.2)) + Dt K * ε) := by
    rw [hlam]
    simp only [dite_eq_left hi, ite_eq_left h]
  have hlam₂ {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (h : (C.cells i hi).centre b.2 ∉ S.ξ.region) : lam i b = 0 := by
    rw [hlam]
    simp only [dite_eq_left hi, ite_eq_right h]
  have hW₀ (x : Site C.size) : 0 ≤ βs K * (E * S.labelProfile x) := mul_nonneg hβ₀.le (mul_nonneg hE₀.le (hpr₀ x))
  have hWn (x : Site C.size) : βs K * (E * S.labelProfile x) ≤ βs K * (E * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hprn x) hE₀.le) hβ₀.le
  have hlamb : ∀ i b, 0 ≤ lam i b ∧ lam i b ≤ 1 / 3072 := by
    intro i b
    by_cases hi : i ≤ C.k
    · by_cases h : (C.cells i hi).centre b.2 ∈ S.ξ.region
      · rw [hlam₁ hi h]
        have k₁ := mul_le_mul_of_nonneg_left (hWn ((C.cells i hi).centre b.2)) hL₀.le
        exact ⟨mul_nonneg hL₀.le (add_nonneg (hW₀ _) p₁), by linarith only [k₁, hsum, hbigε, hbigρ, p₁, p₂, p₃, p₄, r₁, r₂, r₃, r₄, p₁', p₂', p₃', p₄', r₁', r₂', r₃', r₄']⟩
      · rw [hlam₂ hi h]
        norm_num
    · rw [hlam]
      simp only [dite_eq_right hi]
      norm_num
  obtain ⟨t, ht⟩ : ∃ t : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ, t = fun i b ↦ if h : i ≤ C.k then β K * S.labelProfile ((C.cells i h).centre b.2) else 0 := ⟨_, rfl⟩
  have ht₁ {i : ℕ} (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) : t i b = β K * S.labelProfile ((C.cells i hi).centre b.2) := by
    rw [ht]
    simp only [dite_eq_left hi]
  -- the transformation of the components
  have hC₀ : ∀ x ∈ S.outerSites, x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) → ∃ l ∈ G.lieC, ‖l‖ ≤ l₀ ∧ gC x = expU (Complex.I • l) := by
    intro x hx hxn
    obtain ⟨X, hX, hx₃, hxB⟩ := hnearX (q := 6) (by norm_num) hxn
    have hxX : x ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := (S.A.h𝒳 X hX).treatedBox_subset_unionSites hxB
    have h₁ : x ∉ S.ℓ.Ω (S.old + 1) := by
      have h := oldNbhd_mono (by norm_num : 3 ≤ 8) hx₃
      rw [← (S.A.h𝒳 X hX).sdiff_Ω S.old le_rfl hltn] at h
      exact (mem_sdiff.1 h).2
    have h₂ : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old := DomainSeq.sc_le_of_notMem h₁
    have h₄ : (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc x ≤ S.ℓ.toDomainSeq.toDomSeq.sc x + 1 := by
      have k₁ : (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc x ≤ S.old := (S.A.h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd S.A.hL S.A.𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)) hxn)).2
      have k₂ : x ∈ S.ℓ.chainOldΩ S.ops S.ξ.treated ((S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc x) := (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.mem_sc x
      rw [chainOldΩ_of_le_oldOrder k₁] at k₂
      exact ((S.ℓ.le_sc_iff).2 k₂).trans (Nat.le_succ _)
    obtain ⟨l, hl, hln, e⟩ := hgC' X hX (hXY hX hx hxX) x (hboxI hX hxB) h₄
    refine ⟨l, hl, hln.trans ?_, e⟩
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (((hprP x).trans_le (hPm h₂))) hβ₀.le) hL₀.le
    linarith only [k, hl₀, q₀, p₂]
  have hC₁ : ∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, b ∈ outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].layerBonds i hi → ∀ v, (v = b.2 ∨ v = b.2 + unit _ b.1) → (C.cells i hi).centre v ∈ S.ℓ.componentInterior X →
      (C.cells i hi).centre v ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) → ∃ l ∈ G.lieC, ‖l‖ ≤ lam i b ∧ gC ((C.cells i hi).centre v) = expU (Complex.I • l) := by
    intro X hXc i hi b hb hbo v hv hvX hvn
    obtain ⟨hX, hXY'⟩ := mem_componentsIn.1 hXc
    obtain ⟨hin, -, hcell, hprv, -⟩ := hbond i hi b (mem_inter.1 hb).1
    obtain ⟨x, hx⟩ : ∃ x, x = (C.cells i hi).centre v := ⟨_, rfl⟩
    have hprx := hprv v hv
    have hcX : (C.cells i hi).centre b.2 ∈ S.ξ.region := by
      refine hregX hX (hXnear hvX ?_)
      have h₁ : dinf ((C.cells i hi).centre v) ((C.cells i hi).centre b.2) ≤ C.L ^ i := by
        rcases hv with rfl | rfl
        · rw [dinf_self]
          exact Nat.zero_le _
        · rw [dinf_comm]
          exact (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
      exact h₁.trans (Nat.pow_le_pow_right C.L_pos hin)
    have hxb : (C.cells i hi).centre v ∈ C.bondCells hi b := by
      rcases hv with rfl | rfl
      exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
    have h₁ := hcell _ hxb
    have h₂ : (C.cells i hi).centre v ∉ outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].Ω (i + 1) := by
      have h := (DomainSeq.mem_layerBonds _).1 hbo
      rcases hv with rfl | rfl
      exacts [h.2.1, h.2.2]
    rw [← hx] at hvX hvn hprx h₁ h₂ ⊢
    have h₃ : (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc x ≤ i := DomainSeq.sc_le_of_notMem fun h ↦ by
      have h' : x ∈ S.ℓ.chainOldΩ S.ops S.ξ.treated (i + 1) := h
      rcases Nat.lt_or_ge n (i + 1) with hni | hni
      · rw [chainOldΩ_of_gt hni] at h'
        exact notMem_empty _ h'
      · have hdX : ∀ w ∉ (C.pi S.n S.ℓ.ord_le).unionSites X, C.M * C.R S.n * C.L ^ S.n < dinf x w := fun w hw ↦ by
          have h := distGE_componentInterior (ℓ := S.ℓ) X 1 x hvX w (mem_compl.2 hw)
          have hpos : 0 < C.M * C.R S.n * C.L ^ S.n := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
          change 1 * (C.M * C.R S.n * C.L ^ S.n) ≤ dinf x w - 1 at h
          omega
        refine h₂ (DomainSeq.localisedSeq_Ω_subset _ (S.A.h𝒳.mem_outerSeqOn_of_mem_chainOldΩ S.A.hL S.A.𝔫.toBoundaryParams (Y := (C.pi S.n S.ℓ.ord_le).unionSites X) hdX (fun h ↦ hvn (siteNbhd_mono subset_rfl ?_ h)) hni h'))
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ (by norm_num)
    obtain ⟨l, hl, hln, e⟩ := hgC' X hX hXY' x hvX (h₃.trans h₁)
    refine ⟨l, hl, hln.trans ?_, e⟩
    rw [hlam₁ hi hcX]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hprx hβ₀.le) le_rfl) hL₀.le
  -- the averages on the bonds of the stages
  have hstage : ∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, ∀ m (hm : S.old + m < S.n), ∀ b ∈ S.common.layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le ∩ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le S.outerSites, b ∈ S.ℓ.toDomainSeq.layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le →
      b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.ℓ.componentInterior X) → b ∈ S.ℓ.stageFineBonds S.ops X (S.old + m) hm → βs K * P (S.old + m) + Dt K * ε ≤ 1 / 100000 ∧
      ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ βs K * P (S.old + m) + Dt K * ε ∧ C.complexAverages V.config₁ (S.old + m) b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages V.config₂ (S.old + m)).gauge (fun y ↦ gC ((C.cells (S.old + m) (hm.trans_le S.ℓ.ord_le).le).centre y)) b.1 b.2 := by
    intro X hXc m hm b hb hbℓ hbX hbf
    obtain ⟨hX, hXY'⟩ := mem_componentsIn.1 hXc
    obtain ⟨hbS, hbW⟩ := mem_inter.1 hb
    obtain ⟨Y₀, hY₀, hY₀n, e⟩ := hrowC X hX hXY' m hm b hbf hbℓ hbX hbW
    refine ⟨?_, Y₀, hY₀, hY₀n, (hav₁ _ _ b (hseq hbS hbℓ) hbW).1.trans e⟩
    have k := hPn (j := S.old + m) (show S.old + m ≤ n from hm.le)
    linarith only [k, hsum, hbigε, hbigρ, p₁, p₂, p₃, p₄, r₁, r₂, r₃, r₄, p₁', p₂', p₃', p₄', r₁', r₂', r₃', r₄']
  -- the averages of the second configuration lie in the group and act by at most a doubling
  have hAd : ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, C.complexAverages V.config₂ i b.1 b.2 ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (C.complexAverages V.config₂ i b.1 b.2) X‖ ≤ 2 * ‖X‖ := by
    intro i hi b hb
    obtain ⟨hbS, hbW⟩ := mem_inter.1 hb
    have hbW' : b ∈ C.bondsWithin i hi (S.D.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) := hbW
    rcases S.A.h𝒳.layerBonds_commonSeqOn_cases (𝔫 := S.A.𝔫) (hL := S.A.hL) (Y₁ := S.D.Y₁) hbS hbW' with ⟨hbℓ, hbX⟩ | ⟨X, hX, hXc, hbX, hbℓ, ⟨hbN, hbo⟩ | ⟨m, hm, e, hbf⟩⟩ | ⟨hih, hbn⟩ | hbb
    · exact (hav₂ i hi b (S.A.h𝒳.mem_layerBonds_of_mem_commonSeqOn (𝔟 := S.A.𝔫.toBoundaryParams) (hL := S.A.hL) hY₁₂ hYX hbS hbℓ hbW hbX).2.2.1 hbW).2
    · obtain ⟨-, hXY'⟩ := mem_componentsIn.1 hXc
      exact (hav₂ i hi b ((S.A.h𝒳.mem_layerBonds_outerSeq_of_stageSeq (𝔫 := S.A.𝔫) (hL := S.A.hL) hX subset_rfl hbo hbN (Scales.bondsWithin_mono (componentInterior_subset X) hbX)).2.1 S.Y₂ (hXY'.trans hY₁₂)) hbW).2
    · subst e
      obtain ⟨hs, Y₀, hY₀, hY₀n, e⟩ := hstage X hXc m hm b hb hbℓ hbX hbf
      obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
      obtain ⟨e₁, V₁, hV₁, X₀, hX₀, hX₀n, e₂⟩ := hav₁ _ hi b (hseq hbS hbℓ) hbW
      have hs' : Dt K * (ε + S.Φ.ρ.ρ₀ n) ≤ 1 / 100000 := by linarith only [hl₁, hl₁s, hl₀₀]
      have hends (x : Site C.size) : ∃ X ∈ G.lieC, ‖X‖ ≤ 1 / 100000 ∧ gC x = expU (Complex.I • X) := by
        obtain ⟨l, hl, hln, e⟩ := hgC x
        exact ⟨l, hl, hln.trans hs', e⟩
      exact (GaugeGroup.exists_mem_and_row_of_ends (G := G) B.hG (D := C.complexAverages V.config₁ (S.old + m) b.1 b.2) (V := V₁) (M := C.complexAverages V.config₂ (S.old + m) b.1 b.2) (u₁ := gC ((C.cells (S.old + m) hi).centre b.2)) (u₂ := gC ((C.cells (S.old + m) hi).centre (b.2 + unit _ b.1)))
        (ϑ := 1 / 100000) (s := 1 / 100000) hV₁ (by norm_num) le_rfl (by norm_num) le_rfl ⟨X₀, hX₀, hX₀n, e₁.trans e₂⟩ (hends _) (hends _) ⟨Y₀, hY₀, hY₀n.trans hs, e⟩).1
    · obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
      obtain ⟨hn₁, hn₂⟩ := Scales.mem_bondsWithin.1 hbn
      have h := (DomainSeq.mem_layerBonds _).1 hbS
      have hsub := S.A.h𝒳.commonSeqOn_Ω_subset_outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL hY₁₂ i
      have hbo : b ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi := (DomainSeq.mem_layerBonds _).2 ⟨h.1.imp (hsub ·) (hsub ·), S.A.h𝒳.notMem_outerSeqOn_of_notMem_commonSeqOn S.A.𝔫 S.A.hL hYX hih h.2.1 (mem_inter.1 hw₁).1 hn₁, S.A.h𝒳.notMem_outerSeqOn_of_notMem_commonSeqOn S.A.𝔫 S.A.hL hYX hih h.2.2 (mem_inter.1 hw₂).1 hn₂⟩
      exact (hav₂ i hi b hbo hbW).2
    · exact (hbdr i hi b hbb hbW).2.1
  -- the comparison
  obtain ⟨g, Yr, hg₁, hg₂, hg₃, hrow⟩ := S.A.h𝒳.exists_rows_thirdConfig (𝔫 := S.A.𝔫) (hL := S.A.hL) (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) (Z := S.centre) (A := V.args) (H₁ := V.args.form₁) (H₂ := V.args.form₂) (U₁ := V.config₂) (U₂ := S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre V.args)
    (M₁ := C.complexAverages V.config₁) (M₂ := C.complexAverages V.config₂) (gs := gs) (gC := gC) (gb := fun _ ↦ 1) (ϑ := fun i _ ↦ S.ς * (C.spacing i / C.spacing n)) (δ := fun _ _ ↦ K.Cς * ε) (τ := fun i _ ↦ βs K * P i + Dt K * ε) (t := t) (lam := lam) (σ := fun i ↦ βs K * P i + Du K * ε) (l₀ := l₀) (l₁ := l₁) (l₂ := 0)
    B.hG hYX hY₁₂ (fun i hi b hb hbW ↦ (hav₁ i hi b hb hbW).1) (fun i hi b hb hbW ↦ (hav₂ i hi b hb hbW).1) hAd hl₀₀ hl₀₁ le_rfl (hl₀₀.trans hl₀₁) (hl₀₁.trans (hl₁s.trans (by norm_num))) (by norm_num) hlab
    (fun x _ ↦ by
      obtain ⟨l, hl, hln, e⟩ := hgC x
      exact ⟨l, hl, hln.trans (by linarith only [hl₁, hl₀₀]), e⟩)
    hC₀ hlamb (fun X hXc i hi b hb hbo v hv hvX hvn _ ↦ hC₁ X hXc i hi b hb hbo v hv hvX hvn)
    (fun X hXc m hm b hb hbℓ hbX hbf ↦ by
      obtain ⟨hs, h⟩ := hstage X hXc m hm b hb hbℓ hbX hbf
      exact ⟨hs.trans (by norm_num), h⟩)
    (fun x hx hxn hbc ↦ by
      obtain ⟨l, hl, hln, e⟩ := hgs x hx hxn hbc
      exact ⟨l, hl, hln.trans (by linarith only [hl₀, q₀, q₁, p₁, p₁']), e⟩)
    (fun i hi hih b hb hbn ↦ hrows i hi hih b (mem_inter.1 hb).2 hbn)
    (fun i hi b hb hbW ↦ by
      obtain ⟨hbs, -, Y₀, hY₀, hY₀n, e⟩ := hbdr i hi b hb hbW
      refine ⟨fun v _ ↦ ⟨0, (G.lieCSubmodule B.hG).zero_mem, by rw [norm_zero], by rw [smul_zero, expU_zero]⟩, Y₀, hY₀, by rw [ht₁ hi]; exact hY₀n, ?_⟩
      rw [(hav₁ i hi b hbs hbW).1, e, Config.gauge, one_mul, inv_one, mul_one])
  -- the transformation is cut off to the outer sites
  have hout {x : Site C.size} (hx : x ∉ S.ξ.region) : ∃ l ∈ G.lieC, ‖l‖ ≤ 0 ∧ g x = expU (Complex.I • l) := by
    refine hg₂ x (fun X hXc hxX ↦ hx (hregX (mem_componentsIn.1 hXc).1 (componentInterior_subset X hxX))) fun hxn ↦ ?_
    obtain ⟨X, hX, -, hxB⟩ := hnearX (q := 5) (by norm_num) hxn
    exact hx (hregX hX ((S.A.h𝒳 X hX).treatedBox_subset_unionSites hxB))
  have hbase {x : Site C.size} (hx : x ∈ S.outerSites) (hxs : S.common.toDomSeq.sc x = S.old) : ∃ l ∈ G.lieC, ‖l‖ ≤ β K * S.Φ.ρ.ρ₀ S.old + D K * ε ∧ g x = expU (Complex.I • l) := by
    have k₁ : βs K * P S.old ≤ βs K * (E * S.Φ.ρ.ρ₀ S.old) := mul_le_mul_of_nonneg_left ((hPρ _).trans (le_mul_of_one_le_left (hρ₀ _) hE₁)) hβ₀.le
    have k₂ := mul_le_mul_of_nonneg_left k₁ hL₀.le
    have k₃ := hβK (S.Φ.ρ.ρ₀ S.old)
    have k₄ : 0 ≤ β K * S.Φ.ρ.ρ₀ S.old + D K * ε := add_nonneg (mul_nonneg (hβ K).le (hρ₀ _)) (mul_nonneg hDK.le hε₁)
    have k₅ : l₀ ≤ β K * S.Φ.ρ.ρ₀ S.old + D K * ε := by linarith only [hl₀, k₂, k₃, q₀, q₁, hbigε, p₁, p₂, p₃, p₄, p₁', p₂', p₃', p₄']
    by_cases hI : ∃ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, x ∈ S.ℓ.componentInterior X
    · obtain ⟨X, hXc, hxX⟩ := hI
      obtain ⟨hX, hXY'⟩ := mem_componentsIn.1 hXc
      rcases hg₃ X hXc x hx hxX with h | ⟨-, l, hl, hln, e⟩
      · have h₁ : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old := S.A.h𝒳.sc_le_oldOrder_of_sc_commonSeqOn_le S.A.𝔫 S.A.hL hX hXY' hxX hxs.le
        have h₂ : S.old ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := (S.ℓ.le_sc_iff).2 (hΩℓ _ ((S.common.toDomSeq.mem_iff x _).2 hxs.ge))
        have h₃ := S.A.h𝒳.sc_chainOldSeq_le_of_sc_le S.A.hL hX (componentInterior_subset X hxX) h₁
        obtain ⟨l, hl, hln, e⟩ := hgC' X hX hXY' x hxX (h₃.trans (Nat.succ_le_succ h₂))
        refine ⟨l, hl, hln.trans ?_, h.trans e⟩
        have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hprP x).trans_le (hPm h₁)) hβ₀.le) hL₀.le
        linarith only [k, k₅, hl₀, q₀, p₂]
      · exact ⟨l, hl, hln.trans k₅, e⟩
    · obtain ⟨l, hl, hln, e⟩ := hg₂ x (fun X hXc hxX ↦ hI ⟨X, hXc, hxX⟩) fun hxn ↦ by
        obtain ⟨X, hX, -, hxB⟩ := hnearX (q := 5) (by norm_num) hxn
        exact hI ⟨X, mem_componentsIn.2 ⟨hX, hXY hX hx ((S.A.h𝒳 X hX).treatedBox_subset_unionSites hxB)⟩, hboxI hX hxB⟩
      exact ⟨l, hl, hln.trans k₄, e⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, g' = fun x ↦ if x ∈ S.outerSites then g x else 1 := ⟨_, rfl⟩
  have hg'₁ {x : Site C.size} (hx : x ∈ S.outerSites) : g' x = g x := by
    rw [hg']
    exact ite_eq_left hx
  have hg'₂ {x : Site C.size} (hx : x ∉ S.outerSites) : g' x = 1 := by
    rw [hg']
    exact ite_eq_right hx
  refine ⟨g', fun x ↦ ?_, fun i hi b hb ↦ ?_⟩
  · by_cases hx : x ∈ S.outerSites
    · rw [hg'₁ hx]
      split_ifs with hxr hxs
      · exact hbase hx hxs
      · obtain ⟨l, hl, hln, e⟩ := hg₁ x
        exact ⟨l, hl, hln.trans hl₁D, e⟩
      · exact hout hxr
    · refine ⟨0, (G.lieCSubmodule B.hG).zero_mem, ?_, by rw [hg'₂ hx, smul_zero, expU_zero]⟩
      rw [norm_zero]
      split_ifs
      · exact add_nonneg (mul_nonneg (hβ K).le (hρ₀ _)) (mul_nonneg hDK.le hε₁)
      · exact mul_nonneg hDK.le (add_nonneg hε₁ (hρ₀ n))
      · exact le_rfl
  · obtain ⟨hbS, hbW⟩ := mem_inter.1 hb
    obtain ⟨hin, hbΩ, -, -, hPb⟩ := hbond i hi b hbS
    obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
    obtain ⟨hYr, e, hkind⟩ := hrow i hi b hb
    refine ⟨Yr i b, hYr, ?_, e.trans ?_⟩
    · -- the size of the row
      obtain ⟨c, hc⟩ : ∃ c, c = (C.cells i hi).centre b.2 := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = βs K * (E * S.labelProfile c) := ⟨_, rfl⟩
      have hw₀ : 0 ≤ w := hw ▸ hW₀ c
      have hw₀' := hL28 hw₀
      have hPw : βs K * P i ≤ w := by
        rw [hw, hc]
        exact mul_le_mul_of_nonneg_left hPb hβ₀.le
      have hPw' := mul_le_mul_of_nonneg_left hPw hL₀.le
      have hβw : β K * S.labelProfile c = 200 * (B.L * w) := by rw [hw, hβK]
      have hkey (hcr : c ∈ S.ξ.region) {v : ℝ} (h : v ≤ 150 * (B.L * w) + 150 * (B.L * (Dt K * ε + Du K * ε + K.Cς * ε))) : v ≤ S.rowBound (β K) (D K) c := by
        rw [OperationFamily.rowBound, ite_eq_left hcr, hβw]
        have k : D K * a.ε S.n = D K * ε := by rw [hε]
        rw [k]
        linarith only [h, hbigε, hw₀, hw₀', p₁, p₂, p₃, p₄, p₁', p₂', p₃', p₄']
      have hlow : β K * S.labelProfile c ≤ S.rowBound (β K) (D K) c := by
        rw [OperationFamily.rowBound]
        refine le_add_of_nonneg_right ?_
        split_ifs
        · exact mul_nonneg hDK.le (hε ▸ hε₁)
        · exact le_rfl
      have hlamc {v : ℝ} (h : v ≤ 48 * lam i b) : v ≤ S.rowBound (β K) (D K) c := by
        by_cases hcr : c ∈ S.ξ.region
        · rw [hlam₁ hi (hc ▸ hcr), ← hc, ← hw] at h
          exact hkey hcr (by linarith only [h, hw₀, hw₀', p₁, p₂, p₃, p₁', p₂', p₃'])
        · rw [hlam₂ hi (hc ▸ hcr)] at h
          exact (h.trans (by linarith only [mul_nonneg (hβ K).le (hpr₀ c)])).trans hlow
      have hif : (if i = S.old ∧ b ∈ C.bondsMeeting i hi (siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) then 48 * l₀ else 0) ≤ 48 * (B.L * (w + Dt K * ε) + (w + Du K * ε)) := by
        split_ifs with h
        · rw [h.1] at hPw hPw'
          linarith only [hl₀, hPw, hPw']
        · linarith only [hw₀, hw₀', p₁, p₁', p₂]
      rw [← hc]
      rcases hkind with h | ⟨-, h⟩ | ⟨⟨X, hX, hB⟩, -, h⟩ | ⟨⟨X, hX, m, hm, e', hbf⟩, -, h⟩ | ⟨hih, hbn, h⟩ | ⟨-, h⟩
      · exact hlamc h
      · exact hlamc (by rwa [zero_add] at h)
      · -- the bonds of the box
        have hcX : c ∈ S.ξ.region := by
          have h₁ : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
          have h₂ : C.L ^ i ≤ C.L ^ S.n := Nat.pow_le_pow_right C.L_pos hin
          refine hregX hX ?_
          rcases Scales.mem_bondsMeeting.1 (((S.A.h𝒳 X hX).mem_boxBonds S.A.hL).1 hB).2.1 with h' | h'
          · exact hc ▸ (S.A.h𝒳 X hX).treatedBox_subset_unionSites (mem_sdiff.1 h').1
          · refine hXnear (hboxI hX (mem_sdiff.1 h').1) ?_
            rw [dinf_comm, hc]
            exact h₁.trans h₂
        have hϑ : S.ς * (C.spacing i / C.spacing n) ≤ βs K * P i := by
          have k₁ := Hlay ⟨X, hX⟩ i ((S.A.h𝒳 X hX).le_baseOrder_of_mem_boxBonds S.A.hL hB hbΩ)
          rw [hPe] at k₁
          have k₂ := mul_le_mul_of_nonneg_right hςρ (hrat i hin).1
          have k₃ := mul_le_mul_of_nonneg_left k₁ hCς
          have k₄ : K.Cς * (βs K / (K.Cς + 1) * P i) ≤ βs K * P i := by
            have e₁ : K.Cς * (βs K / (K.Cς + 1) * P i) = K.Cς / (K.Cς + 1) * (βs K * P i) := by ring
            rw [e₁]
            exact mul_le_of_le_one_left (mul_nonneg hβ₀.le (hP₀ i)) ((div_le_one (by linarith only [hCς])).2 (by linarith only))
          linarith only [k₂, k₃, k₄]
        rw [hlam₁ hi (hc ▸ hcX), ← hc, ← hw] at h
        exact hkey hcX (by linarith only [h, hif, hϑ, hPw, hw₀, hw₀', p₁, p₂, p₃, p₁', p₂', p₃'])
      · -- the bonds of the stages
        subst e'
        have hcX : c ∈ S.ξ.region := hregX hX (hc ▸ (Scales.mem_bondsWithin.1 ((S.A.h𝒳 X hX).stageFineBonds_subset_bondsWithin _ hm hbf)).1)
        exact hkey hcX (by linarith only [h, hif, hPw, hw₀, hw₀', p₁, p₂, p₃, p₁', p₂', p₃'])
      · -- the finer bonds next to the old region
        obtain ⟨X, hX, -, hxB⟩ := hnearX (q := 5) (by norm_num) (Scales.mem_bondsWithin.1 hbn).1
        have hcX : c ∈ S.ξ.region := hregX hX (hc ▸ (S.A.h𝒳 X hX).treatedBox_subset_unionSites hxB)
        exact hkey hcX (by linarith only [h, hPw, hw₀, hw₀', p₁, p₂, p₃, p₁', p₂', p₃'])
      · -- the boundary bonds
        rw [ht₁ hi, ← hc] at h
        exact h.trans hlow
    · -- the ends of the bond are their own block centres
      have h := (DomainSeq.mem_layerBonds _).1 hbS
      have hends {v : Site (C.cellNum i)} (hv : (C.cells i hi).centre v ∉ S.common.Ω (i + 1)) (hvW : (C.cells i hi).centre v ∈ S.outerSites) : S.common.cellGauge g ((C.cells i hi).centre v) = S.common.cellGauge g' ((C.cells i hi).centre v) := by
        have hbc : SmallFieldBlocks.bc S.common.toDomSeq ((C.cells i hi).centre v) = (C.cells i hi).centre v := SmallFieldBlocks.bc_eq_self_of_inLat _ (inLat_of_le (DomainSeq.sc_le_of_notMem hv) (CubeGrid.inLat_centre (C.cells_side i hi) v))
        rw [DomainSeq.cellGauge, DomainSeq.cellGauge, hbc, hg'₁ hvW]
      rw [ComplexData.gauge_apply_of_le _ _ hi, ComplexData.gauge_apply_of_le _ _ hi]
      exact congrArg₂ (fun u v ↦ expU (Complex.I • Yr i b) * (u * C.complexAverages V.config₂ i b.1 b.2 * v⁻¹)) (hends h.2.1 hw₁) (hends h.2.2 hw₂)

/-- **The averages of the second and the third configuration** (Core, the proof of `prop:third-configuration`): for every number `β` which is chosen before `c_b` there is a constant `D`, such that for small couplings the averages on the bonds of the common sequence differ by at most `β2^{-(n-m)}ρ_{0,m}` with the layer `m` of the label at the bond, with a further
`Dε_n` in the components, in one gauge, which is `1` outside the components, differs from `1` by at most `D(ε_n + ρ_{0,n})` in them, and by at most `βρ_{0,h} + Dε_n` at their sites of the layer `h`. -/
theorem forSmall_rowBounds [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) (hβb : OperationConstants.IsBoundaryFree β) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.ThirdLink →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ (open scoped Classical in if x ∈ S.ξ.region then if S.common.toDomSeq.sc x = S.old then β K * S.Φ.ρ.ρ₀ S.old + D K * a.ε n else D K * (a.ε n + S.Φ.ρ.ρ₀ n) else 0) ∧ g x = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ S.common.layerBonds i hi ∩ C.bondsWithin i hi S.outerSites, ∃ Y ∈ G.lieC, ‖Y‖ ≤ S.rowBound (β K) (D K) ((C.cells i hi).centre b.2) ∧
        C.complexAverages (S.config₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages (S.config₂ (y * Complex.I))).gauge (S.common.cellGauge g) i b.1 b.2 := by
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_rowBounds_point B hβ hβb
  refine ⟨D, hD, ((H.and (OperationFamily.forSmall_hasSource B)).and (OperationFamily.forSmall_isClose_member B hϑ)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨H, hS⟩, hC⟩ L y hy
  exact H L.toSecondLink (L.toSecondLink.member (y * Complex.I)) (L.toSecondLink.isPoint_member hy) ((hS L.toSecondLink).1 y hy) (hC L y hy) (L.hasThirdBound_member hy)

end CoreLean.WilsonLoop

end
