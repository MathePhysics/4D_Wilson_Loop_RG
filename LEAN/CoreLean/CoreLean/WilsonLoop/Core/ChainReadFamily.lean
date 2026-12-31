module

public import CoreLean.WilsonLoop.Core.ChainJoined
public import CoreLean.WilsonLoop.Core.ExcessFamily

/-!
# The configurations of a chain are read by the terms

Core, `prop:chain-membership`(iii), `prop:membership-chain`: a configuration `e^{ia₀𝔡}𝐔` whose excess `𝔡` over the argument `𝐔` belongs to a holomorphic family with the bounds of `eq:excess-hypothesis` is read by a term of a smaller scale.

## Main statements

* `ExplicitConditions.hasRoom`: the room of a pair near a set of sites from its explicit conditions.
* `StepFrame.isReadPair_of_isExcessOn`: **a configuration with an excess is read by a term**.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks PairConcrete AverageHolo SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational WalkFamilies CoreTerm

/-- **The room of a pair near a set of sites from its explicit conditions**: a pair whose explicit conditions hold with the factors `d_i` has the room `b` at the sites of `Zs` if these factors are `θc_{j,i} - b2^{-(n-i)}`, or if no site of its domain lies in `Zs`. -/
theorem ExplicitConditions.hasRoom {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {P : PairData S N} {n : ℕ} {b : ℝ} {Zs : Set (Tor (ellT S.L S.mT))} {d : ℕ → ℝ} {A' : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)} (hβd : 0 ≤ Q.βd) (h0 : P.Ω 0 = Set.univ) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i)
    (h : ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ.ρ₀ ρ.ρ₁ ρ.CJ P.Ub P.J P.U A' K ψ p) (hd : (d = fun i ↦ ρ.θ * layerFactor ρ.β P.j i - b * 2⁻¹ ^ (n - i)) ∨ ∀ z ∈ P.X, z ∉ Zs) : P.HasRoom Q ρ n b Zs := by
  have key (t : ℕ → ℝ) : LayerLe P.Ω P.Ω P.j P.j (P.X ∩ Zs) (fun i ↦ d i * t i) fun i ↦ (ρ.θ * layerFactor ρ.β P.j i - b * 2⁻¹ ^ (n - i)) * t i := by
    intro x hx l m hl hm
    obtain rfl | hd := hd
    · obtain rfl := (inLayer_le le_rfl hanti (fun _ _ ↦ subset_rfl) hl hm).antisymm (inLayer_le le_rfl hanti (fun _ _ ↦ subset_rfl) hm hl)
      exact ⟨le_rfl, fun _ _ _ _ hT ↦ hT⟩
    · exact absurd hx.2 (hd _ hx.1)
  exact ⟨A', K, ψ, p, h.restrict hβd h0 Set.inter_subset_left (key ρ.ρ₀) (key ρ.ρ₁) (key fun i ↦ ρ.ρ₀ i / ρ.CJ)⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {e : ℕ} {he : e ≤ C.mT} {R₁ : ℕ} {D : DomainSeq C.toScales e he R₁}

/-- **A configuration with an excess is read by a term** (Core, `prop:chain-membership`(iii), `prop:membership-chain`): let the arguments `𝐔(z)` with the currents of their bases `W₀(z)` satisfy on the segment from `-i` to `i` the explicit conditions for the scale `n ≥ j` of the label on `Y`, which contains the set `X ∩ W` of the term, and let `𝔡(z)` be excesses on
`X ∩ W` with the bound `ρ`, which has the room `eq:excess-hypothesis`; let all of them be holomorphic on the segment and real at the real `z` near zero, and let the gauge field `U` be regular near `X` and in the layers, with the factors of the scale `j`, and a critical root of the scale `j` on `X ∩ W`.  Then a configuration which is `e^{ia₀𝔡(i)}𝐔(i)` on the bonds of `X ∩ W` is read by the terms of the scale `j` with the set
`X`, if the configurations `e^{ia₀𝔡(z)}𝐔(z)` satisfy the condition on a base over `U`: for `j < n` on the smaller sets and with the room of a rotation near the anchors, and for `j = n` on the larger sets. -/
theorem StepFrame.isReadPair_of_isExcessOn {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) {ℓ : Label C n} {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj : j ≤ n) (hjk : j ≤ Φ.D₀.toSeqDom.k) (hL : 28 ≤ C.L) (hN : 4 < C.size) (hβd : 0 ≤ Φ.Q₀.βd) {X : Finset (Site C.size)}
    {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hΩ : Ω 0 = Set.univ) (hXY : C.toTorus (X ∩ ℓ.support) ⊆ Y) {U : Config N C.size}
    (hU : selfRoot Φ.c.hG Φ.D₀.toSeqDom j (fun l ↦ C.toTorus (ℓ.Ω l)) (C.toTorus (X ∩ ℓ.support)) (U.cast Φ.D₀.size_eq_N0) ∈ criticalRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr Φ.bases)
    (hUl : IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg (fun i ↦ Φ.ρ.factor (readSize n j) j i * Φ.ρ.reg i) (selfRoot Φ.c.hG Φ.D₀.toSeqDom j (fun l ↦ C.toTorus (ℓ.Ω l)) (C.toTorus (X ∩ ℓ.support)) (U.cast Φ.D₀.size_eq_N0)).P)
    (hreg : IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j (fun l ↦ C.toTorus (ℓ.Ω l))
      (extSet Φ.D₀.toSeqDom (C.toScales.toTorus X) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j)) ∩ latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) (U.cast Φ.D₀.size_eq_N0))
    -- the room of the excess
    {ρ : Site C.size → ℝ} (hρs : ∀ x ∈ X ∩ ℓ.support, ρ x ≤ 1 / 1024)
    (hlay : ∀ x ∈ X ∩ ℓ.support, ∀ i ≤ j, x ∈ layerOf ℓ.Ω j (X ∩ ℓ.support) i → ∀ m, InLayer Φ.D₀.toSeqDom Ω n m (x.cast Φ.D₀.size_eq_N0) → i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      (i = m → 20 * Φ.ρ.CJ * Φ.ρ.Cα * ρ x ≤ min (Φ.ρ.β * Φ.ρ.θ / 2) ((1 - Φ.ρ.θ) * (1 - Φ.ρ.β)) * 2⁻¹ ^ (n - m) * Φ.ρ.ρ₀ m) ∧ (i < m → 20 * Φ.ρ.CJ * Φ.ρ.Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ min (Φ.ρ.β * Φ.ρ.θ / 2) ((1 - Φ.ρ.θ) * (1 - Φ.ρ.β)) * Φ.ρ.ρ₀ i))
    -- the family
    {Ub W₀ : ℂ → Config N C.size} {A' 𝔡 : ℂ → Form1 N C.size} {P : ℂ → BaseForms N Φ.D₀.toSeqDom} {F : ℂ → SecondEntryForms N C.size} (hPA : ∀ z, (P z).A = Form1.cast Φ.D₀.size_eq_N0 (A' z))
    (h : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd Ω n Y (fun m ↦ Φ.ρ.θ * layerFactor Φ.ρ.β n m) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ ((Ub (y * Complex.I)).cast Φ.D₀.size_eq_N0) (Form1.cast Φ.D₀.size_eq_N0 (current (C.spacing 0 : ℂ) Φ.c.hG (W₀ (y * Complex.I))))
      (U.cast Φ.D₀.size_eq_N0) (P (y * Complex.I)).A (P (y * Complex.I)).K (P (y * Complex.I)).ψ (P (y * Complex.I)).p)
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, D.IsExcessOn Φ.c.hG (X ∩ ℓ.support) Φ.Q₀.βd U (Ub (y * Complex.I)) (W₀ (y * Complex.I)) ρ (𝔡 (y * Complex.I)) (F (y * Complex.I)))
    (hUa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn (X ∩ ℓ.support), AnalyticAt ℂ (fun z ↦ (Ub z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (h𝔡a : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn (X ∩ ℓ.support), AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) (y * Complex.I))
    (hPa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt Y P (y * Complex.I)) (hFa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, SecondEntryForms.IsAnalyticOn (X ∩ ℓ.support) F (y * Complex.I))
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn (X ∩ ℓ.support), Ub x b.1 b.2 ∈ G.carrier ∧ 𝔡 x b.1 b.2 ∈ G.lie) ∧ FormsReal G Y (P x) ∧ (F x).IsRealOn G (X ∩ ℓ.support))
    -- the configurations are their own bases
    (h𝔅 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ W : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom), (∀ b ∈ bondsIn (X ∩ ℓ.support), W b.1 (b.2.cast Φ.D₀.size_eq_N0) = expMul (C.spacing 0 : ℂ) (𝔡 (y * Complex.I)) (Ub (y * Complex.I)) b.1 b.2) →
      Φ.bases.holds j (fun l ↦ C.toTorus (ℓ.Ω l)) (C.toTorus (X ∩ ℓ.support)) (U.cast Φ.D₀.size_eq_N0) W)
    -- the Hölder bound of their forms
    (hH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ B : Form1 N (SequenceAverages.N0 Φ.D₀.toSeqDom), (∀ b ∈ bondsIn (X ∩ ℓ.support), B b.1 (b.2.cast Φ.D₀.size_eq_N0) ∈ G.lieC ∧ C.spacing 0 * ‖B b.1 (b.2.cast Φ.D₀.size_eq_N0)‖ ≤ 1 / 8 ∧
        expMul (aC Φ.D₀.toSeqDom) B (U.cast Φ.D₀.size_eq_N0) b.1 (b.2.cast Φ.D₀.size_eq_N0) = expMul (C.spacing 0 : ℂ) (𝔡 (y * Complex.I)) (Ub (y * Complex.I)) b.1 b.2) →
      HasHolderBound Φ.D₀.toSeqDom ((1 + Φ.Q₀.βd) / 2) (fun l ↦ C.toTorus (ℓ.Ω l)) j (C.toTorus (X ∩ ℓ.support)) (fun i ↦ Φ.ρ.factor (readSize n j) j i * Φ.ρ.ρ₁ i) (U.cast Φ.D₀.size_eq_N0) B)
    -- the configuration
    {R : Config N C.size} (hR : EqOnBondsIn (X ∩ ℓ.support) R (expMul (C.spacing 0 : ℂ) (𝔡 Complex.I) (Ub Complex.I))) :
    Φ.IsReadPair ℓ (readSize n j) (readRegions n j 𝒬) j X R := by
  have hv := hΦ.valid
  have hθ : 0 ≤ Φ.ρ.θ := by linarith only [hv.half_le]
  have hN₁ : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hL₁ : (28 : ℝ) ≤ (Φ.D₀.toSeqDom.L : ℝ) := by exact_mod_cast hL
  -- the radii are small
  have hsm (i : ℕ) : √N * Φ.ρ.ρ₀ i ≤ 1 / 512 ∧ Φ.ρ.ρ₁ i ≤ 1 / 1024 := by
    have h₁ : (Φ.D₀.toSeqDom.L : ℝ) ^ 2 * (Φ.ρ.ρ₀ i + Φ.ρ.ρ₁ i) ≤ 1 / (512 * √N) := hv.small i
    have h₂ := hv.ρ₀_nonneg i
    have h₃ := hv.ρ₁_nonneg i
    have h₄ : Φ.ρ.ρ₀ i + Φ.ρ.ρ₁ i ≤ (Φ.D₀.toSeqDom.L : ℝ) ^ 2 * (Φ.ρ.ρ₀ i + Φ.ρ.ρ₁ i) := le_mul_of_one_le_left (add_nonneg h₂ h₃) (one_le_pow₀ (by linarith only [hL₁]))
    have h₅ : (2 : ℝ) * (Φ.ρ.ρ₀ i + Φ.ρ.ρ₁ i) ≤ (Φ.D₀.toSeqDom.L : ℝ) ^ 2 * (Φ.ρ.ρ₀ i + Φ.ρ.ρ₁ i) := mul_le_mul_of_nonneg_right ((by linarith only [hL₁] : (2 : ℝ) ≤ Φ.D₀.toSeqDom.L).trans (le_self_pow₀ (by linarith only [hL₁]) two_ne_zero)) (add_nonneg h₂ h₃)
    have h₆ : √N * (Φ.ρ.ρ₀ i + Φ.ρ.ρ₁ i) ≤ 1 / 512 := by
      have h₇ := mul_le_mul_of_nonneg_left (h₄.trans h₁) (zero_le_one.trans hN₁)
      have h₈ : √N * (1 / (512 * √N)) = 1 / 512 := by field_simp
      exact h₇.trans h₈.le
    have h₉ : 1 / (512 * √(N : ℝ)) ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hN₁])
    exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₃) (zero_le_one.trans hN₁)).trans h₆, by linarith only [h₅, h₁, h₉, h₂]⟩
  obtain ⟨W, hW, hWa, hEa, hEr, hE, hE'⟩ := exists_family_of_isExcessOn Φ.D₀ Φ.c.hG hL hN hθ hv.lt_one.le hv.β_nonneg hv.β_le hβd hv.one_le_CJ hv.one_le_Cα hv.ρ₀_nonneg hv.ρ₁_nonneg hv.growth₀ hv.growth₁ hv.ρ₀_le (fun i ↦ (hsm i).1) (fun i ↦ (hsm i).2) hΩ hXY hρs hj hlay hPA h hF hUa h𝔡a hPa hFa hreal
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hWR : ∀ b ∈ bondsIn (X ∩ ℓ.support), W Complex.I b.1 (b.2.cast Φ.D₀.size_eq_N0) = R b.1 b.2 := fun b hb ↦ (hW _ b hb).trans (hR b hb).symm
  -- the room near the anchors
  have hroom : (⟨j, fun l ↦ C.toTorus (ℓ.Ω l), C.toTorus (X ∩ ℓ.support), W Complex.I, current (aC Φ.D₀.toSeqDom) Φ.c.hG (W Complex.I), U.cast Φ.D₀.size_eq_N0⟩ : PairData Φ.D₀.toSeqDom N).HasRoom Φ.Q₀ Φ.ρ n
      (Φ.ρ.θ * Φ.ρ.β / 8) {z | ∃ q ∈ readRegions n j 𝒬, z ∈ anchorSites Φ.D₀ Φ.Da q} := by
    by_cases hjn : j < n
    · have h₂ := hE' hjn 1 h1
      rw [Complex.ofReal_one, one_mul] at h₂
      exact h₂.hasRoom hβd ℓ.toDomainSeq.toSeqDom.Ω_zero (fun i _ ↦ ℓ.toDomainSeq.toSeqDom.Ω_succ i) (.inl rfl)
    · have h₂ := hE 1 h1
      rw [Complex.ofReal_one, one_mul] at h₂
      refine h₂.hasRoom hβd ℓ.toDomainSeq.toSeqDom.Ω_zero (fun i _ ↦ ℓ.toDomainSeq.toSeqDom.Ω_succ i) (.inr ?_)
      rintro z - ⟨q, hq, -⟩
      rw [readRegions, ite_eq_right hjn] at hq
      exact absurd hq (Finset.notMem_empty q)
  have hE'' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd (fun l ↦ C.toTorus (ℓ.Ω l)) j (C.toTorus (X ∩ ℓ.support)) (Φ.ρ.factor (readSize n j) j) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ (W (y * Complex.I))
      (current (aC Φ.D₀.toSeqDom) Φ.c.hG (W (y * Complex.I))) (U.cast Φ.D₀.size_eq_N0) ((P (y * Complex.I)).withExcess Φ.D₀ (A' (y * Complex.I)) (𝔡 (y * Complex.I)) (F (y * Complex.I))).A ((P (y * Complex.I)).withExcess Φ.D₀ (A' (y * Complex.I)) (𝔡 (y * Complex.I)) (F (y * Complex.I))).K
      ((P (y * Complex.I)).withExcess Φ.D₀ (A' (y * Complex.I)) (𝔡 (y * Complex.I)) (F (y * Complex.I))).ψ ((P (y * Complex.I)).withExcess Φ.D₀ (A' (y * Complex.I)) (𝔡 (y * Complex.I)) (F (y * Complex.I))).p := fun y hy ↦ by
    refine (hE y hy).mono hβd ?_ ?_ (fun i _ ↦ ?_) hv.ρ₀_nonneg hv.ρ₁_nonneg (zero_le_one.trans hv.one_le_CJ)
    · exact ℓ.toDomainSeq.toSeqDom.Ω_zero
    · exact fun i _ ↦ ℓ.toDomainSeq.toSeqDom.Ω_succ i
    · by_cases hjn : j < n
      · rw [ite_eq_left hjn, readSize, ite_eq_left hjn]
        exact le_rfl
      · obtain rfl : j = n := le_antisymm hj (not_lt.1 hjn)
        rw [ite_eq_right hjn, readSize, ite_eq_right hjn]
        exact le_rfl
  have key : Φ.IsReadPair ℓ (readSize n j) (readRegions n j 𝒬) j X ((W Complex.I).cast Φ.D₀.size_eq_N0.symm) := by
    refine (Φ.isReadPair_of_family hΦ hn hj hjk (fun _ ↦ rfl) rfl hU hUl hreg hWa hEa hEr hE'' (fun y hy ↦ hH y hy _ fun b hb ↦ ?_) (fun y hy ↦ h𝔅 y hy _ fun b hb ↦ hW _ b hb) hroom fun μ x ↦ ?_).imp fun _ h ↦ h.1
    · have hb' : b.2.cast Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toTorus (X ∩ ℓ.support))) b.1 := (cast_mem_bondsOf_fineSet_iff (Φ.D₀.ef_preimage_toTorus (X ∩ ℓ.support))).2 hb
      exact ⟨(hE'' y hy).form_mem _ _ hb', by
        have h₂ := (hE'' y hy).a0_form_le hv (by exact ℓ.toDomainSeq.toSeqDom.Ω_zero) hb'
        rwa [Φ.D₀.a0_toSeqDom] at h₂, ((hE'' y hy).rep _ _ hb').symm.trans (hW _ b hb)⟩
    · have h₂ := Config.cast_apply_cast Φ.D₀.size_eq_N0.symm (W Complex.I) μ (x.cast Φ.D₀.size_eq_N0)
      rw [Site.cast_symm_cast] at h₂
      exact h₂.symm
  obtain ⟨Q, hQj, hQΩ, hQX, hQJ, hQr, hQm, hQU, hQc⟩ := key
  have hRW : EqOnBondsIn (X ∩ ℓ.support) R ((W Complex.I).cast Φ.D₀.size_eq_N0.symm) := fun b hb ↦ by
    have h₂ := Config.cast_apply_cast Φ.D₀.size_eq_N0.symm (W Complex.I) b.1 (b.2.cast Φ.D₀.size_eq_N0)
    rw [Site.cast_symm_cast] at h₂
    exact (hWR b hb).symm.trans h₂.symm
  exact ⟨Q, hQj, hQΩ, hQX, hQJ, hQr, hQm, fun b hb ↦ (hRW b hb).trans (hQU b hb), fun b hb ↦ (current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) Φ.c.hG hRW hb).trans (hQc b hb)⟩

end CoreLean.WilsonLoop

end
