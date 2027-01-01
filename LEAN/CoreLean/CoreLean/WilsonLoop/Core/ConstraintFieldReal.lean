module

public import CoreLean.RetainedBackgroundMovedDataRegular
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.AxialSmallness
public import CoreLean.WilsonLoop.Core.ConstraintFieldCurve

/-!
# The constraint field of data with values in the group

Core, `eq:constraint-field`, `lem:collar-flow` (real arguments): at two regular data with values in `G` which are
near each other the constraint field has values in `𝔤`.  The transports of the exterior blocks are means of
holonomies with values in `G` near each other, hence in `G`; the site factors are exponentials of means of
logarithms in `𝔤`; the constraint is the logarithm of a product in `G` near `1`.  Hence the derivative of the
constraint field along a curve of data which is real at real parameters is in `𝔤`.

## Main statements

* `CoreLean.RetainedVariational.exists_exterior_transport_mem`.
* `CoreLean.RetainedVariational.exists_constraintField_moved_mem_lie`.
* `CoreLean.RetainedVariational.exists_deriv_constraintField_mem_lie_of_regular`.

## References

* Core `eq:constraint-field`, `eq:block-mean-factor`, `lem:group-mean`, `lem:moved-transports`, `lem:collar-flow`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge LatticePaths
  BlockPaths RelativeAverage RetainedCloseTransports BlockHolonomies Filter

open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transports of the exterior blocks at regular data with values in `G` are in `G`** (Core,
`lem:group-mean`, `lem:moved-transports`(iii)). -/
theorem exists_exterior_transport_mem (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r) {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V : LBond S → (Mat)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → RegularDataOn S W V ε →
        (∀ c, V c ∈ G.carrier) →
      ∀ (c : LBond S) (n : ℕ), c.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT),
        (p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) → p ∉ S.Ω (n + 1) →
      ∀ x : Pts (hS S), blockTransport .mean (layerConfig S V n)
        (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x ∈ G.carrier := by
  have hm : 0 < GaugeGroup.meanRadiusOf r := GaugeGroup.meanRadiusOf_pos hr.pos
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨GaugeGroup.meanRadiusOf r / (Real.sqrt N * (6 * (L : ℝ) ^ 2)), by positivity, ?_⟩
  intro S hSL hRM W hW V ε hε hε' hVr hV c n hc p hp hout x
  have hn : n ≤ S.k := by
    have h : c.scale ≤ S.k := c.property.1
    omega
  have hgf : LatticeKappa.IsGField G (layerConfig S V n) := by
    classical
    intro i x
    unfold layerConfig
    dsimp only
    split_ifs with h
    · exact hV ⟨_, h⟩
    · exact G.carrier.one_mem
  have hP : PlaqBoundHS (layerConfig S V n)
      (RegB (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) ε := by
    intro i k y hy
    rw [← RetainedCloseTransports.block_eq_regB] at hy
    exact critical_regular_layer_data_plaquette_on S V n hε hVr hn
      (background_exterior_block_layer_on S hRM W hW c n hc p hp hout) i k y hy
  have hh : ((hS S : ℕ) : ℝ) ≤ L := by
    have he := SequenceAverages.L_eq S
    exact_mod_cast (by omega : hS S ≤ L)
  refine hr.trans_mem_of_norm_quotG_sub_one_le hG hgf fun i ↦ ?_
  refine (RelativeAverage.norm_quotG_sub_one_le_of_plaqBoundHS hgf.gauge hP hε x i).trans ?_
  rw [le_div_iff₀ (by positivity)] at hε'
  refine le_trans ?_ hε'
  have h₁ : ((hS S : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ Real.sqrt N * 6 * ε)
  linarith only [h₂]

/-- **The constraint field of two near data with values in `G` has values in `𝔤`** (Core,
`eq:constraint-field`): for regular data `V₀` with values in `G` and rows `B` with values in `𝔤`, small depending
on `G` and `L` only, `𝖻(e^{iB}V₀, V₀)` is in `𝔤` at every bond. -/
theorem exists_constraintField_moved_mem_lie (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ ε₀ ρ : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Mat)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → RegularDataOn S W V₀ ε →
        (∀ c, V₀ c ∈ G.carrier) →
      ∀ B : LBond S → Mat, ‖B‖ ≤ ρ → (∀ c, B c ∈ G.lie) →
      ∀ c, constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀ c ∈ G.lie := by
  have hG := G.lieInput_of_compactSpace
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  have hrp := hr.pos
  obtain ⟨ε₁, hε₁, htmem⟩ := exists_exterior_transport_mem (N := N) hG hr hL
  obtain ⟨ε₂, r₂, hε₂, hr₂, htrans⟩ := retained_background_exterior_transport_on (N := N) G L hL
  obtain ⟨ε₃, Cd, hε₃, hCd, hmoved⟩ := retained_background_moved_data_regular_on G G.isClosed_mats L
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hCd₀ : 0 < Cd := by linarith only [hCd]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (r / 8) (1 / 64) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  have hκ₁ : 8 * κ ≤ r := by have := hκ ▸ min_le_left (r / 8) (1 / 64); linarith only [this]
  have hκ₂ : 64 * κ ≤ 1 := by have := hκ ▸ min_le_right (r / 8) (1 / 64); linarith only [this]
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (min ε₂ ε₃) (min ε₁ (ε₁ / Cd)) := ⟨_, rfl⟩
  have hε₀p : 0 < ε₀ := by rw [hε₀]; positivity
  have hεl := hε₀.le
  simp only [le_min_iff] at hεl
  obtain ⟨⟨e₂, e₃⟩, e₁, e₄⟩ := hεl
  have e₄' : Cd * ε₀ ≤ ε₁ := (le_div_iff₀' hCd₀).1 e₄
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min r₂ ε₀) (min (κ / (192 * L)) κ) := ⟨_, rfl⟩
  have hρp : 0 < ρ := by rw [hρ]; positivity
  have hρl := hρ.le
  simp only [le_min_iff] at hρl
  obtain ⟨⟨ρ₁, ρ₂⟩, ρ₃, ρ₄⟩ := hρl
  have ρ₃' : 192 * L * ρ ≤ κ := (le_div_iff₀' (by positivity)).1 ρ₃
  refine ⟨ε₀, ρ, hε₀p, hρp, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B hB hBl c
  have hV₀r' : RegularDataOn S W V₀ ε₀ := fun j i k x hp hx ↦ (hV₀r j i k x hp hx).trans hε'
  obtain ⟨hVm, hVr⟩ := hmoved S hSL hRM W hW V₀ ε₀ hε₀p.le e₃ hV₀r' hV₀ B (hB.trans ρ₂) hBl
  have hstar {X : (Mat)ˣ} (hX : X ∈ G.carrier) : ‖((X⁻¹ : (Mat)ˣ) : Mat)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem hX))
  -- products in `G` near `1`
  have hmul {X Y : (Mat)ˣ} (hX : X ∈ G.carrier) {a b : ℝ} (hXa : ‖(X : Mat) - 1‖ ≤ a)
      (hYb : ‖(Y : Mat) - 1‖ ≤ b) : ‖((X * Y : (Mat)ˣ) : Mat) - 1‖ ≤ a + b := by
    have he : ((X * Y : (Mat)ˣ) : Mat) - 1 = ((X : Mat) - 1) + (X : Mat) * ((Y : Mat) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add hXa ((norm_mul_le _ _).trans ?_))
    rw [CStarRing.norm_of_mem_unitary (G.unitary _ hX), one_mul]
    exact hYb
  -- the factor at an end of the bond
  have hfactor (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      constraintFactor S .mean (retainedBackgroundMovedData V₀ B) V₀ c.scale p ∈ G.carrier ∧
      ‖(constraintFactor S .mean (retainedBackgroundMovedData V₀ B) V₀ c.scale p : Mat) - 1‖ ≤
        2 * κ := by
    have h1 : (1 : (Mat)ˣ) ∈ G.carrier ∧ ‖((1 : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * κ :=
      ⟨G.carrier.one_mem, by rw [Units.val_one, sub_self, norm_zero]; positivity⟩
    cases hc : c.scale with
    | zero => simpa only [constraintFactor] using h1
    | succ n =>
      by_cases hin : p ∈ S.Ω (n + 1)
      · simpa only [constraintFactor, ite_eq_left hin] using h1
      · simp only [constraintFactor, ite_eq_right hin]
        refine expMeanLog_mem_near_of_lie_ratios S G G.isClosed_mats _ (by positivity)
          (by linarith only [hκ₂, hκ₀, Real.log_two_gt_d9]) fun x ↦ ?_
        have h₁ := (htrans S hSL hRM W hW V₀ ε₀ hε₀p.le e₂ hV₀r' hV₀ B (hB.trans ρ₁) c n hc p hp hin x).1
        have h₂ := htmem S hSL hRM W hW (retainedBackgroundMovedData V₀ B) (Cd * ε₀) (by positivity)
          e₄' hVr hVm c n hc p hp hin x
        have h₃ := htmem S hSL hRM W hW V₀ ε₀ hε₀p.le e₁ hV₀r' hV₀ c n hc p hp hin x
        obtain ⟨Q, hQ⟩ : ∃ Q : (Mat)ˣ, Q = blockTransport .mean
            (layerConfig S (retainedBackgroundMovedData V₀ B) n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
            (blockTransport .mean (layerConfig S V₀ n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ := ⟨_, rfl⟩
        have hQG : Q ∈ G.carrier := by rw [hQ]; exact G.carrier.mul_mem h₂ (G.carrier.inv_mem h₃)
        have hQ₁ : ‖(Q : Mat) - 1‖ ≤ κ := by
          rw [hQ]
          refine h₁.trans (le_trans ?_ ρ₃')
          exact mul_le_mul_of_nonneg_left hB (by positivity)
        rw [← hQ]
        refine ⟨(1 / Complex.I : ℂ) • LogM (Q : Mat),
          hr.smul_logM_mem_lie hQG (hQ₁.trans (by linarith only [hκ₁, hκ₀])), ?_, ?_⟩
        · refine Units.ext ?_
          rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
          exact (exp_LogM (hQ₁.trans_lt (by linarith only [hκ₂, hκ₀]))).symm
        · rw [norm_smul, norm_div, Complex.norm_I, norm_one, div_one, one_mul]
          exact (RegularAverages.norm_LogM_le (hQ₁.trans (by linarith only [hκ₂, hκ₀]))).trans
            (by linarith only [hQ₁])
  obtain ⟨f₁, f₂⟩ := hfactor _ (Or.inl rfl)
  obtain ⟨g₁, g₂⟩ := hfactor _ (Or.inr rfl)
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : (Mat)ˣ, F₁ = constraintFactor S .mean (retainedBackgroundMovedData V₀ B) V₀
    c.scale c.val.2.1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : (Mat)ˣ, F₂ = constraintFactor S .mean (retainedBackgroundMovedData V₀ B) V₀
    c.scale (S.bend c.scale c.val.2.1 c.val.2.2) := ⟨_, rfl⟩
  rw [← hF₁] at f₁ f₂
  rw [← hF₂] at g₁ g₂
  -- the quotient whose logarithm is the constraint
  obtain ⟨Q, hQ⟩ : ∃ Q : (Mat)ˣ, Q = F₁⁻¹ * retainedBackgroundMovedData V₀ B c * F₂ * (V₀ c)⁻¹ :=
    ⟨_, rfl⟩
  have hQG : Q ∈ G.carrier := by
    rw [hQ]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem f₁) (hVm c)) g₁)
      (G.carrier.inv_mem (hV₀ c))
  have hQ₁ : ‖(Q : Mat) - 1‖ ≤ 6 * κ := by
    have he : Q = F₁⁻¹ * (expU (Complex.I • B c) * (V₀ c * F₂ * (V₀ c)⁻¹)) := by
      rw [hQ, retainedBackgroundMovedData]; group
    have k₁ : ‖((V₀ c * F₂ * (V₀ c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * κ :=
      (norm_conj_sub_one' (G.unitary _ (hV₀ c))).trans_le g₂
    have hBc : ‖B c‖ ≤ κ := ((norm_le_pi_norm B c).trans hB).trans ρ₄
    have k₂ : ‖((expU (Complex.I • B c) : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * κ :=
      (CoreLean.norm_expU_I_smul_sub_one_le_two_mul
        (hBc.trans (by linarith only [hκ₂, hκ₀]))).trans (by linarith only [hBc])
    have k₃ : ‖((F₁⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * κ := by
      have he₁ : ((F₁⁻¹ : (Mat)ˣ) : Mat) - 1 = -(((F₁⁻¹ : (Mat)ˣ) : Mat) * ((F₁ : Mat) - 1)) := by
        rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
      rw [he₁, norm_neg]
      refine (norm_mul_le _ _).trans ?_
      rw [hstar f₁, one_mul]; exact f₂
    rw [he]
    refine (hmul (G.carrier.inv_mem f₁) k₃ (hmul (GaugeGroup.expU_I_smul_mem (hBl c)) k₂ k₁)).trans ?_
    linarith only []
  have h₁ := hr.smul_logM_mem_lie hQG (hQ₁.trans (by linarith only [hκ₁, hκ₀]))
  have h₂ : constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀ c =
      ((c.ac⁻¹ : ℝ) : ℂ) • ((1 / Complex.I : ℂ) • LogM (Q : Mat)) := by
    rw [hQ, hF₁, hF₂, smul_smul]
    unfold constraintField
    refine congrArg₂ (· • ·) ?_ rfl
    rw [mul_inv, Complex.ofReal_inv, one_div, mul_comm]
  rw [h₂]
  exact G.smul_mem_lie h₁ _

/-- **The constraint field of a real curve of data has a real derivative** (Core, `lem:collar-flow`, real
arguments), at regular data `V₀` with values in `G`, along a curve of data which starts at `V₀` and has values
in `G` at real parameters, on the bonds which the constraint field reads at `c`. -/
theorem exists_deriv_constraintField_mem_lie_of_regular (G : GaugeGroup N) [CompactSpace G.carrier]
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Mat)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → RegularDataOn S W V₀ ε →
        (∀ c, V₀ c ∈ G.carrier) →
      ∀ (V : ℂ → LBond S → (Mat)ˣ) (c : LBond S),
      (∀ b, criticalRegularConstraintUses S c b → V 0 b = V₀ b) →
      (∀ b, criticalRegularConstraintUses S c b → ContinuousAt (fun σ ↦ (V σ b : Mat)) 0) →
      (∀ᶠ t : ℝ in 𝓝 0, ∀ b, criticalRegularConstraintUses S c b → V t b ∈ G.carrier) →
      ∀ d : Mat, HasDerivAt (fun σ ↦ constraintField S .mean (V σ) V₀ c) d 0 → d ∈ G.lie := by
  classical
  have hG := G.lieInput_of_compactSpace
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  have hrp := hr.pos
  obtain ⟨ε₀, ρ, hε₀, hρ, hmain⟩ := exists_constraintField_moved_mem_lie (N := N) G hL
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ V c hV hVc hVm d hd
  refine RetainedUnit.hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie G.isClosed_mats) hd ?_
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min r (min (1 / 2) (ρ / 2)) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  have hκl := hκ.le
  simp only [le_min_iff] at hκl
  obtain ⟨κ₁, κ₂, κ₃⟩ := hκl
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ b, criticalRegularConstraintUses S c b →
      ‖((V t b * (V₀ b)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ κ := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hb : criticalRegularConstraintUses S c b
    · have h₂ : ContinuousAt (fun σ : ℂ ↦ ‖((V σ b * (V₀ b)⁻¹ : (Mat)ˣ) : Mat) - 1‖) 0 := by
        refine ContinuousAt.norm (ContinuousAt.sub ?_ continuousAt_const)
        simp only [Units.val_mul]
        exact (hVc b hb).mul continuousAt_const
      have h₃ : ∀ᶠ σ : ℂ in 𝓝 0, ‖((V σ b * (V₀ b)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < κ := by
        refine h₂.eventually (gt_mem_nhds ?_)
        beta_reduce
        rw [hV b hb, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
        exact hκ₀
      have h₄ : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
        have := Complex.continuous_ofReal.tendsto 0
        rwa [Complex.ofReal_zero] at this
      exact (h₄.eventually h₃).mono fun _ h₅ _ ↦ h₅.le
    · exact .of_forall fun _ h₃ ↦ absurd h₃ hb
  filter_upwards [hnear, hVm] with t ht htm
  obtain ⟨B, hB⟩ : ∃ B : LBond S → Mat, B = fun b ↦ if criticalRegularConstraintUses S c b then
    (1 / Complex.I : ℂ) • LogM ((V t b * (V₀ b)⁻¹ : (Mat)ˣ) : Mat) else 0 := ⟨_, rfl⟩
  have hBl (b : LBond S) : B b ∈ G.lie := by
    rw [hB]
    by_cases hb : criticalRegularConstraintUses S c b
    · simp only [ite_eq_left hb]
      exact hr.smul_logM_mem_lie (G.carrier.mul_mem (htm b hb) (G.carrier.inv_mem (hV₀ b)))
        ((ht b hb).trans κ₁)
    · simp only [ite_eq_right hb]; exact G.zero_mem_lie
  have hBn : ‖B‖ ≤ ρ := by
    refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun b ↦ ?_
    rw [hB]
    by_cases hb : criticalRegularConstraintUses S c b
    · simp only [ite_eq_left hb]
      rw [norm_smul, norm_div, Complex.norm_I, norm_one, div_one, one_mul]
      have h := RegularAverages.norm_LogM_le ((ht b hb).trans κ₂)
      linarith only [h, ht b hb, κ₃]
    · simp only [ite_eq_right hb, norm_zero]; exact hρ.le
  have h₁ := hmain S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B hBn hBl c
  rw [constraintField_congr_of_uses (V := V t) (V' := retainedBackgroundMovedData V₀ B) V₀
    fun b hb ↦ ?_]
  · exact h₁
  · have h₂ : expU (Complex.I • B b) = V t b * (V₀ b)⁻¹ := Units.ext (by
      rw [expU_val, hB]
      simp only [ite_eq_left hb]
      rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
      exact exp_LogM ((ht b hb).trans_lt (κ₂.trans_lt (by norm_num))))
    rw [retainedBackgroundMovedData, h₂, inv_mul_cancel_right]

end CoreLean.RetainedVariational
