module

public import CoreLean.WilsonLoop.Core.ExplicitOpen
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.LieValuedProduct

/-!
# Complex moves near a parameter

Core, `def:chain-pair`(iii)–(v), `lem:average-domain`, `lem:logarithm`: a configuration which is a small move of a gauge field at one parameter, and which depends holomorphically on the parameter with values in `G^c`, is a small move near this parameter, with the same transformation.

* `eventually_mem_complexified_prod`: **values in `G^c` near a point of the segment**.
* `exists_isComplexMoveOn_near`: **a complex move at a parameter is one near it**.
* `DomainSeq.exists_analyticAt_average_gaugedMove`: **the average of the gauged move is holomorphic at a parameter at which the configuration is a small move**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open ParamExp AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- **Values in `G^c` near a point of the segment** (Core, `lem:logarithm`): if a family of matrices is holomorphic at a point `(s₀, iy)`, and at the points `(s, it)` with `s` near `s₀` and `|t| ≤ 1` its values are `e^{iX}V` with one `V` in `G` and small `X` in `𝔤^c`, then its values near `(s₀, iy)` are in `G^c`. -/
theorem eventually_mem_complexified_prod [ConnectedSpace G.carrier] {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] (hG : G.LieInput) {f : 𝓔 × ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ} {V : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hV : V ∈ G.carrier) {s₀ : 𝓔} {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hf : AnalyticAt ℂ (fun q ↦ (f q : Matrix (Fin N) (Fin N) ℂ)) (s₀, (y : ℂ) * Complex.I)) (h : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ X ∈ G.lieC, ‖X‖ ≤ 1 / 1024 ∧ f (s, (t : ℂ) * Complex.I) = expU (Complex.I • X) * V) :
    ∀ᶠ q in 𝓝 (s₀, (y : ℂ) * Complex.I), f q ∈ G.complexified := by
  have hg : AnalyticAt ℂ (fun q ↦ ((f q * V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (s₀, (y : ℂ) * Complex.I) := by
    simp only [Units.val_mul]
    exact hf.mul analyticAt_const
  have hlog {X : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 1024) : LogM ((expU (Complex.I • X) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = Complex.I • X := by
    rw [expU_val, LogM_exp (by rw [norm_smul, Complex.norm_I, one_mul]; linarith only [hX, Real.log_two_gt_d9])]
  have hn : ‖((f (s₀, (y : ℂ) * Complex.I) * V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    obtain ⟨X, -, hXn, e⟩ := h.self_of_nhds y hy
    rw [e, mul_inv_cancel_right]
    exact (norm_expU_I_smul_sub_one_le_two_mul (hXn.trans (by norm_num))).trans_lt (by linarith only [hXn])
  have hl : AnalyticAt ℂ (fun q ↦ LogM ((f q * V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (s₀, (y : ℂ) * Complex.I) :=
    AnalyticAt.comp_of_eq (g := LogM) (f := fun q ↦ ((f q * V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (x := (s₀, (y : ℂ) * Complex.I)) (analyticOnNhd_LogM _ hn) hg rfl
  have hmem := eventually_mem_lieC_prod (G := G) hG hy hl (h.mono fun s hs t ht ↦ by
    obtain ⟨X, hX, hXn, e⟩ := hs t ht
    rw [e, mul_inv_cancel_right, hlog hXn]
    exact (G.lieCSubmodule hG).smul_mem Complex.I hX)
  filter_upwards [hmem, (hg.continuousAt.sub continuousAt_const).norm.eventually_lt_const hn] with q h₁ h₂
  have e : f q = expU (Complex.I • ((-Complex.I) • LogM ((f q * V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) * V := by
    have e₁ : expU (Complex.I • ((-Complex.I) • LogM ((f q * V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) = f q * V⁻¹ := by
      refine Units.ext ?_
      rw [expU_val, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_LogM h₂]
    rw [e₁, inv_mul_cancel_right]
  rw [e]
  exact mul_mem (Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem (-Complex.I) h₁, rfl⟩) (GaugeGroup.carrier_le_complexified (G := G) hV)

/-- **A complex move at a parameter is one near it** (Core, `def:chain-pair`(iii)–(v), `lem:logarithm`): let `W(z₀) = (e^{ia₀F}U)^k` on the bonds of `T`, with the conditions `IsComplexMoveOn` for the constant `ρ` in all layers of a sequence, and let `W` and `H` be holomorphic at `z₀`, with values in `G^c` and `𝔤^c` near `z₀`. Then there are forms `A(z)`, holomorphic at `z₀`, such that near `z₀` these conditions hold for `A(z)`, `H(z)`, the same transformation `k`, and any larger constant. -/
theorem exists_isComplexMoveOn_near [ConnectedSpace G.carrier] (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {T : Finset (Site S.size)} {U : GField G S.size} {F : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {H : 𝓔 → Form1 N S.size} {W : 𝓔 → Config N S.size} {z₀ : 𝓔} {ρ ρ' : ℝ} (hρ : ρ < ρ') (hρ₁ : ρ ≤ 1 / 1024) (h : ∀ j ≤ S.k, IsComplexMoveOn G ρ ρ (S.spacing j) (T ∩ D.Ω j) U F (H z₀) k (W z₀))
    (hW : ∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ (W z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) (hWG : ∀ᶠ z in 𝓝 z₀, ∀ b ∈ bondsIn T, W z b.1 b.2 ∈ G.complexified)
    (hH : ∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ H z b.1 b.2) z₀) (hHG : ∀ᶠ z in 𝓝 z₀, ∀ b ∈ bondsIn T, H z b.1 b.2 ∈ G.lieC) :
    ∃ A : 𝓔 → Form1 N S.size, (∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ A z b.1 b.2) z₀) ∧ ∀ᶠ z in 𝓝 z₀, ∀ j ≤ S.k, IsComplexMoveOn G ρ' ρ' (S.spacing j) (T ∩ D.Ω j) U (A z) (H z) k (W z) := by
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hs : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs₀.ne'
  have hT₀ : T ∩ D.Ω 0 = T := by rw [D.Ω_zero, inter_univ]
  have h₀ := h 0 (Nat.zero_le _)
  rw [hT₀] at h₀
  have hkc (x : Site S.size) (hx : x ∈ T) : k x ∈ G.complexified := sup_le le_rfl (GaugeGroup.carrier_le_complexified (G := G)) (h₀.gauge_mem x hx)
  -- the configuration before the transformation
  obtain ⟨V, hV⟩ : ∃ V : 𝓔 → Config N S.size, ∀ z μ x, V z μ x = (k x)⁻¹ * W z μ x * k (x + unit _ μ) := ⟨fun z μ x ↦ (k x)⁻¹ * W z μ x * k (x + unit _ μ), fun _ _ _ ↦ rfl⟩
  have hVa (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) : AnalyticAt ℂ (fun z ↦ (V z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
    simp only [hV, Units.val_mul]
    exact (analyticAt_const.mul (hW b hb)).mul analyticAt_const
  have hV₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) : V z₀ b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • F b.1 b.2) * U.toConfig b.1 b.2 := by
    rw [hV, h₀.eqOn b hb, Config.gauge, moveC, Pi.smul_apply, Pi.smul_apply, smul_smul]
    group
  have hVG : ∀ᶠ z in 𝓝 z₀, ∀ b ∈ bondsIn T, V z b.1 b.2 ∈ G.complexified := hWG.mono fun z hz b hb ↦ by
    rw [hV]
    exact mul_mem (mul_mem (inv_mem (hkc _ (mem_bondsIn.1 hb).1)) (hz b hb)) (hkc _ (mem_bondsIn.1 hb).2)
  obtain ⟨A, hA⟩ : ∃ A : 𝓔 → Form1 N S.size, ∀ z μ x, A z μ x = (1 / (Complex.I * (S.spacing 0 : ℂ))) • LogM ((V z μ x * (U.toConfig μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := ⟨fun z μ x ↦ (1 / (Complex.I * (S.spacing 0 : ℂ))) • LogM ((V z μ x * (U.toConfig μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ), fun _ _ _ ↦ rfl⟩
  have key (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) := eventually_logForm (G := G) (T := 𝓔) (a₀ := z₀) (V := fun z ↦ V z b.1 b.2) (U := U.toConfig b.1 b.2) (A₀ := F b.1 b.2) (a := (S.spacing 0 : ℂ)) hs (GField.isGField_toConfig U b.1 b.2) (hVa b hb).continuousAt (hVG.mono fun z hz ↦ hz b hb) (hV₀ b hb)
    ((G.lieCSubmodule hG).smul_mem _ (h₀.base_le b hb).1) (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]; exact (h₀.base_le b hb).2.trans hρ₁)
  have hAa (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) : AnalyticAt ℂ (fun z ↦ A z b.1 b.2) z₀ := by
    simp only [hA]
    have h₁ : AnalyticAt ℂ (fun z ↦ ((V z b.1 b.2 * (U.toConfig b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
      simp only [Units.val_mul]
      exact (hVa b hb).mul analyticAt_const
    exact (AnalyticAt.comp_of_eq (g := LogM) (f := fun z ↦ ((V z b.1 b.2 * (U.toConfig b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (x := z₀) (analyticOnNhd_LogM _ (key b hb).2.2.self_of_nhds.1) h₁ rfl).fun_const_smul (c := 1 / (Complex.I * (S.spacing 0 : ℂ)))
  have hA₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn T) : A z₀ b.1 b.2 = F b.1 b.2 := by
    rw [hA]
    exact (key b hb).1
  refine ⟨A, hAa, ?_⟩
  have hbd : ∀ᶠ z in 𝓝 z₀, ∀ j ∈ Set.Iic S.k, ∀ b ∈ bondsIn (T ∩ D.Ω j), S.spacing j * ‖A z b.1 b.2‖ ≤ ρ' ∧ S.spacing j * ‖H z b.1 b.2‖ ≤ ρ' := by
    refine (eventually_all_finite (Set.finite_Iic S.k)).2 fun j hj ↦ (eventually_all_finset _).2 fun b hb ↦ ?_
    have hbT : b ∈ bondsIn T := bondsIn_mono inter_subset_left hb
    have h₁ : S.spacing j * ‖A z₀ b.1 b.2‖ < ρ' := by rw [hA₀ b hbT]; exact ((h j hj).base_le b hb).2.trans_lt hρ
    have h₂ : S.spacing j * ‖H z₀ b.1 b.2‖ < ρ' := ((h j hj).form_le b hb).2.trans_lt hρ
    filter_upwards [(continuousAt_const.mul (hAa b hbT).continuousAt.norm).eventually_lt_const h₁, (continuousAt_const.mul (hH b hbT).continuousAt.norm).eventually_lt_const h₂] with z k₁ k₂
    exact ⟨k₁.le, k₂.le⟩
  have hex : ∀ᶠ z in 𝓝 z₀, ∀ b ∈ bondsIn T, A z b.1 b.2 ∈ G.lieC ∧ V z b.1 b.2 = expU (Complex.I • ((S.spacing 0 : ℂ) • A z b.1 b.2)) * U.toConfig b.1 b.2 := by
    refine (eventually_all_finset _).2 fun b hb ↦ (key b hb).2.2.mono fun z hz ↦ ?_
    have hI : Complex.I * (S.spacing 0 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hs
    refine ⟨by rw [hA]; exact (G.lieCSubmodule hG).smul_mem _ hz.2, ?_⟩
    have e₁ : expU (Complex.I • ((S.spacing 0 : ℂ) • A z b.1 b.2)) = V z b.1 b.2 * (U.toConfig b.1 b.2)⁻¹ := by
      refine Units.ext ?_
      rw [expU_val, smul_smul, hA, smul_smul, mul_one_div_cancel hI, one_smul, exp_LogM hz.1]
    rw [e₁, inv_mul_cancel_right]
  filter_upwards [hbd, hex, hHG] with z h₁ h₂ h₃ j hj
  have hsub : bondsIn (T ∩ D.Ω j) ⊆ bondsIn T := bondsIn_mono inter_subset_left
  refine ⟨fun q hq ↦ ((h j hj).plaq_le q hq).trans (mul_le_mul_of_nonneg_right hρ.le (sq_nonneg _)), fun b hb ↦ ?_, fun b hb ↦ ⟨(h₂ b (hsub hb)).1, (h₁ j hj b hb).1⟩, fun b hb ↦ ⟨h₃ b (hsub hb), (h₁ j hj b hb).2⟩, (h j hj).gauge_mem, (h j hj).gauge_le⟩
  have e := (h₂ b (hsub hb)).2
  rw [hV] at e
  rw [Config.gauge, moveC, Pi.smul_apply, Pi.smul_apply, ← e]
  group

/-- **The average of the gauged move is holomorphic at a parameter at which the configuration is a small move** (Core, `def:chain-pair`(iii)–(v), `lem:gauged-covariance`, `lem:average-domain`(ii)): there is `ρ > 0`, depending on `G` and `L` only, such that this holds on the bonds whose blocks lie in `T ∩ Ω_i`, for a union `T` of blocks of the sequence, if the conditions `IsComplexMoveOn` hold with the constant `ρ` at the parameter alone, and the configuration and the form are holomorphic there, with values in `G^c` and `𝔤^c` near it. -/
theorem DomainSeq.exists_analyticAt_average_gaugedMove [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {T : Finset (Site S.size)}, D.IsBlockUnion T → ∀ {U : GField G S.size} {F : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {H : 𝓔 → Form1 N S.size} {W : 𝓔 → Config N S.size} {z₀ : 𝓔}, (∀ j ≤ S.k, IsComplexMoveOn G ρ ρ (S.spacing j) (T ∩ D.Ω j) U F (H z₀) k (W z₀)) →
      (∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ (W z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) → (∀ᶠ z in 𝓝 z₀, ∀ b ∈ bondsIn T, W z b.1 b.2 ∈ G.complexified) →
      (∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ H z b.1 b.2) z₀) → (∀ᶠ z in 𝓝 z₀, ∀ b ∈ bondsIn T, H z b.1 b.2 ∈ G.lieC) →
      ∀ i (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)), S.bondCells hi b ⊆ T ∩ D.Ω i → AnalyticAt ℂ (fun z ↦ (S.complexAverage i hi (D.gaugedMove (H z) (W z)) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
  obtain ⟨ρ, hρ, Hav⟩ := DomainSeq.exists_analyticAt_complexAverage_gaugedMove (N := N) (G := G) hG L
  refine ⟨min (ρ / 2) (1 / 1024), by positivity, ?_⟩
  intro S hS hmT e he R _ D T hT U F k 𝓔 _ _ H W z₀ h hW hWG hH hHG i hi b hb
  obtain ⟨A, hA, hnear⟩ := exists_isComplexMoveOn_near hG D (ρ' := ρ) ((min_le_left _ _).trans_lt (by linarith only [hρ])) (min_le_right _ _) h hW hWG hH hHG
  have hcell (x : Site S.size) (hx : x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1)) : (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) ⊆ T ∩ D.Ω (D.toDomSeq.sc x) := by
    have hxb : x ∈ S.bondCells hi b := by
      rcases hx with rfl | rfl
      exacts [S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b]
    exact subset_inter (hT x (mem_inter.1 (hb hxb)).1) (D.isUnion_cells (D.toDomSeq.sc_le x) x (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x)))
  exact Hav hS hmT D (A := A) (H := H) (k := fun _ ↦ k) (W := W) (hnear.mono fun z hz ↦ (hz i hi).mono hb le_rfl le_rfl) (fun x hx ↦ hnear.mono fun z hz ↦ (hz _ (D.toDomSeq.sc_le x)).mono (hcell x hx) le_rfl le_rfl) (T := T) (hb.trans inter_subset_left)
    (fun x hx ↦ (hcell x hx).trans inter_subset_left) (fun d hd ↦ ⟨hA d hd, hH d hd⟩) fun x _ ↦ analyticAt_const

end CoreLean.WilsonLoop

end
