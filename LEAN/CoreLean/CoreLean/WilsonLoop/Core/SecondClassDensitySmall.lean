module

public import CoreLean.WilsonLoop.Core.BodyLayerSum
public import CoreLean.WilsonLoop.Core.LumpedRealSmall
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.TreatedDensityBound

/-!
# The density of a component of the second class for small couplings

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (4): for small couplings the density of a component `X` of the second class, with the number of its relic region, is at most `exp(K(X) + B(X) + E(X) + C (N + 1) ℓ^{4r+2})` times a Gaussian weight of the outer variables
of `X` times the density of its old region.

The exponent is `4r + 2` and not the Core's `4r + 1`: at complex arguments the relic term is compared with its value at a real one by the property of the densities on the relic terms (`BoundaryFamily.IsRelicTerm.dist_le`), whose number `𝒩_X` is of the order `ℓ^{4r+2}`. The Core uses the
integrals at complex pairs (`prop:component-integral-complex`) instead.

* `StepFrame.Run.separated_after`: the labels of a sequence of densities are separated.
* `StepFrame.UntreatedChain.extendsIn`: a label which extends the last label of a chain on the set of the chain extends the first one.
* `StepFrame.HasTermsBound`: the regular terms and the `𝐑`-terms of a density in a region are at most the costs of its layers.
* `AdmissibleConstants.exists_oldRegionActionBound_le`, `AdmissibleConstants.exists_relicCount_le`: the error of `lem:old-region-factor` and the number `𝒩_X` for small couplings.
* `HasSupportMovedMinimiser.exists_hasSecondClassDensityBound`: the bound of the densities.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

/-- **The labels of a sequence of densities are separated** (Core, `lem:labels-separated`). -/
theorem Run.separated_after {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) :
    ∀ j (hj : j ≤ n) (i : (𝓡.after j hj).density.Index), ((𝓡.after j hj).density.term i).label.Separated
  | 0, hj, i => fun j _ hj' ↦ absurd hj' (Nat.not_lt_zero j)
  | j + 1, hj, i => by
    obtain ⟨p, -, -, D, w, F, hF, 𝒜, S, hS, -, -, -, hp⟩ := (𝓡.isOperationOf j hj).exists_part i
    obtain ⟨π, hπ, -⟩ := (𝓡.isStepOf j hj).exists_index
    obtain ⟨d, hd⟩ := hπ p.1
    have h1 : ((𝓡.fresh j hj).formed p.1).1.label.Separated := by
      rw [hd]
      exact Label.step_separated _ d.T.hLR (separated_after 𝓡 j (Nat.le_of_succ_le hj) _)
    have h2 : ((𝓡.after (j + 1) hj).formed i).1.label.Separated := by
      rw [hp]
      exact Label.rLabel_separated _ (C.lt_L_mul_R_of_le_L hL (j + 1)) h1
    exact h2

/-- A label which extends the last label of a chain on the set of the chain extends the first one there. -/
theorem UntreatedChain.extendsIn {C : CubeSystem} {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h j : ℕ} {t₀ : FormedTerm C G h} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field} (hc : Φ.UntreatedChain hL K S t₀ t b)
    {n : ℕ} {ℓ : Label C n} (hext : ℓ.ExtendsIn t.1.label S) : ℓ.ExtendsIn t₀.1.label S := by
  induction hc with
  | refl => exact hext
  | step hk d a ht hc ih =>
    have hext' : ℓ.ExtendsIn (stepLabel d.T _ _ _) S := hext
    exact ih hext'.of_step
  | @operation j t b Dc P s D r ρ w F hF 𝒜 Q hQ ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) S := hext
    exact ih (hext'.of_rLabel hS)

/-- **The regular terms and the `𝐑`-terms of a density in a region** (Core, `lem:component-cost`): at the configurations at which the terms are read, their sum in a set `Y` is at most the sum of the costs of the layers of `Y` with the factor `E`. -/
def HasTermsBound {C : CubeSystem} (Φ : StepFrame C G) {n : ℕ} (α E β' : ℝ) (ϱ : Density C G n) : Prop :=
  ∀ ℓ, (ϱ.term ℓ).label.Separated → ∀ {Y : Finset (Site C.size)} {U : GField G C.size}, Φ.ReadsTermsIn (ϱ.term ℓ).label (ϱ.term ℓ).action Y α U →
    ‖(ϱ.term ℓ).action.regularPartIn ϱ.couplings (ϱ.term ℓ).label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + (ϱ.term ℓ).action.rPartIn (ϱ.term ℓ).label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
      ∑ i : Fin n, E * (1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) * ((ϱ.term ℓ).layerCount (i + 1) ((ϱ.term ℓ).label.succ_le_k i) Y : ℝ)

end StepFrame

namespace AdmissibleConstants

/-- **The error of `lem:old-region-factor` for small couplings** (Core, the proof of `lem:second-class-factor`): it is at most `C N ℓ^{4r}`, `N` the depth, since the exponential of `M R_{h+1}` is less than every power of the coupling. -/
theorem exists_oldRegionActionBound_le (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L) (M : ℕ) {Co Cω δ : ℝ} (hCo : 0 ≤ Co) (hCω : 0 ≤ Cω) (hδ : 0 < δ) {aStar : ℝ} (ha : 0 ≤ aStar) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k, P.oldOrder n < n → P.depth = S.depth a ĝ n →
      Label.oldRegionActionBound S.toCubeSystem P n Co Cω δ (S.coupling n) ≤ Cη * P.depth * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) := by
  have hr := a.two_le_r
  refine ⟨Co * (L * M * (L * L)) ^ 4 * aStar * (Cω * aStar), by positivity, ?_⟩
  filter_upwards [a.eventually_forall_log_ref (eventually_ge_atTop 1), a.eventually_R_oldOrder_succ_le_mul hL,
    a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold 1 0 one_pos (by positivity : 0 < δ / 2) (one_lt_two.trans_le hr))] with γ hx hRh hexp S ĝ hS hg hSL hSM P hPa n hn hold hdep
  subst hSL hSM hPa
  have hx := hx hS hg n hn
  have hR := hS.R_le_mul_log_rpow hn (Real.one_le_rpow hx (by linarith only [hr]))
  have ho : P.oldOrder n = n - S.depth a ĝ n := by rw [← hdep]; rfl
  have hR₁ : (S.R (P.oldOrder n + 1) : ℝ) ≤ S.L * S.R n := by rw [ho]; exact_mod_cast hRh hS hg rfl n hn (ho ▸ hold)
  have hR₂ : (S.R n : ℝ) ≤ S.R (P.oldOrder n + 1) := by exact_mod_cast S.R_le_R hold hn
  have hM₁ : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.one_lt_L.le
  have ht₀ := hS.ref_pos hn
  have hex : Real.exp (-(δ * (S.L * S.M * S.R (P.oldOrder n + 1)))) ≤ ĝ n ^ 2 := by
    have h := hexp hS hg n hn _ ((hS.log_rpow_le_R hn).trans (hR₂.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hL₁ hM₁))))
    rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at h
    calc Real.exp (-(δ * (S.L * S.M * S.R (P.oldOrder n + 1)))) = Real.exp (-(δ / 2 * (S.L * S.M * S.R (P.oldOrder n + 1)))) ^ 2 := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := by gcongr
  have hgex : (S.coupling n ^ 2)⁻¹ * Real.exp (-(δ * (S.L * S.M * S.R (P.oldOrder n + 1)))) ≤ 1 := by
    have h1 : (S.coupling n ^ 2)⁻¹ ≤ (ĝ n ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ht₀.le (hS.ref_le_coupling n hn) 2)
    calc _ ≤ (ĝ n ^ 2)⁻¹ * ĝ n ^ 2 := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxd] at hx hR ⊢
  have hx₀ : 0 < x := one_pos.trans_le hx
  have h4 : (x ^ a.r) ^ 4 ≤ x ^ (4 * a.r + 1) := by
    rw [Real.rpow_add hx₀, Real.rpow_one, show 4 * a.r = a.r * (4 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hx₀.le]
    exact le_mul_of_one_le_right (by positivity) hx
  have hR₃ : (S.R (P.oldOrder n + 1) : ℝ) ≤ S.L * (S.L * x ^ a.r) := hR₁.trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
  unfold Label.oldRegionActionBound Label.oldRegionFieldBound
  calc _ = Co * P.aStar * (Cω * P.aStar) * P.depth * (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 * ((S.coupling n ^ 2)⁻¹ * Real.exp (-(δ * (S.L * S.M * S.R (P.oldOrder n + 1))))) := by ring
    _ ≤ Co * P.aStar * (Cω * P.aStar) * P.depth * (S.L * S.M * (S.L * (S.L * x ^ a.r)) : ℝ) ^ 4 * 1 := by gcongr
    _ = Co * (S.L * S.M * (S.L * S.L)) ^ 4 * P.aStar * (Cω * P.aStar) * P.depth * (x ^ a.r) ^ 4 := by ring
    _ ≤ _ := by gcongr

/-- **The number `𝒩_X` of a relic region for small couplings** (Core, `prop:density`(iii)): it is at most `C ℓ^{4r+2}`. -/
theorem exists_relicCount_le (a : AdmissibleConstants) (L : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
      0 ≤ relicCount S.toCubeSystem ĝ n ∧ relicCount S.toCubeSystem ĝ n ≤ Cr * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 2) := by
  have hr := a.two_le_r
  have hD := PolymerGrid.D7_pos
  refine ⟨2 * PolymerGrid.D7 * (104 * L) ^ 4, by positivity, ?_⟩
  filter_upwards [a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hx S ĝ hS hg hSL n hn
  subst hSL
  have hx := hx hS hg n hn
  have hR := hS.R_le_mul_log_rpow hn (Real.one_le_rpow hx (by linarith only [hr]))
  have hl : Real.log ((ĝ n ^ 2)⁻¹) = Real.log (ĝ n ^ (-2 : ℤ)) := by rw [zpow_neg]; rfl
  unfold relicCount
  rw [hl]
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxd] at hx hR ⊢
  have hx₀ : 0 < x := one_pos.trans_le hx
  have h4 : (x ^ a.r) ^ 4 * x ^ 2 = x ^ (4 * a.r + 2) := by
    rw [Real.rpow_add hx₀, Real.rpow_two, show 4 * a.r = a.r * (4 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hx₀.le]
  refine ⟨by positivity, ?_⟩
  calc _ ≤ 2 * PolymerGrid.D7 * (104 * (S.L * x ^ a.r)) ^ 4 * x ^ 2 := by gcongr
    _ = _ := by rw [← h4]; ring

end AdmissibleConstants

variable [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The density of a component of the second class for small couplings** (Core, the proof of `lem:second-class-factor`, step (4)), with the exponent `4r + 2` of the head of the file: the property `StepFrame.Run.HasSecondClassDensityBound` holds for a density `ϱ'` which the operation forms from the
fresh density `ϱ`, if the regular terms and the `𝐑`-terms of both are at most the costs of their layers with the factor `E₁`, and the numbers `𝒩` of the frame are those of `relicCount`. -/
theorem HasSupportMovedMinimiser.exists_hasSecondClassDensityBound (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Cw : ℝ) (eMc₀ : ℕ), 1 ≤ Cw ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ Cd : ℝ⦄ ⦃Mmin : ℕ⦄ ⦃ρmin : ℕ → ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin → K.TwoMinimisersComparison hr hG eMc Kd Q → Cw ≤ Q.Cs →
      summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc → 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ (Kc : StepConsts G) (a : AdmissibleConstants) (M : ℕ) (ν : LumpedNumbers) (M₀ : ℝ), Mmin ≤ M → 0 < M₀ → 0 < a.p₀ → a.p₁ ≤ a.q₀ → a.q₀ ≤ a.q₁ → ν.c₉ = c₉ → ν.B₈ = B₈ → ν.Kd = Kd → ν.smallness = c₉ * (M : ℝ)⁻¹ ^ 10 → 0 < ν.εf → 0 ≤ ν.A → 0 < ν.δ₂ → 0 < ν.δ₅ →
    ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch b : ℝ, 0 ≤ E₁ → 0 < β' → 0 ≤ B₀ → kappaC + 1 ≤ κ → 8 < κ₀ → 0 ≤ E₀c → 0 ≤ b →
    ∃ CR : ℝ, 0 ≤ CR ∧ ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → (∀ j, 1 ≤ j → j ≤ S.k → |(S.coupling (j - 1) ^ 2)⁻¹ - (S.coupling j ^ 2)⁻¹| ≤ b) →
      ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (Φ : StepFrame S.toCubeSystem G), (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ S.eM₂ → Φ.c.historyTests.UsesMeanTransports → S.κs ≤ 1 / 4 →
      Φ.IsFor (S.stepNumbers ĝ) κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → (∀ q, Φ.Sp.relicNumber q = relicCount S.toCubeSystem Φ.s.ĝ q.1) → ∀ (op : ℕ → ROperationParams) (β : ℝ), Φ.IsOperationNumbers op a.thresholdData β M₀ aStar →
      ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (hk : n < S.k) (𝓡 : Φ.Run op hL ν Kc n hk.le) (ϱ ϱ' : IndexedDensity S.toCubeSystem G (n + 1) hk) (w : ℕ), 𝓡.IsNext hk ϱ → Φ.IsConstructed w ϱ' → ϱ'.density.couplings = ϱ.density.couplings →
        Φ.HasTermsBound ν.α E₁ β' ϱ.density → Φ.HasTermsBound ν.α E₁ β' ϱ'.density →
        𝓡.HasSecondClassDensityBound heM₁ E₁ β' (WalkFamilies.gammaGap Kc.hG Kc.R₀ Kc.𝔫.rM) CR (4 * a.r + 2) ϱ ϱ' := by
  have hL1 : 1 < L := by omega
  obtain ⟨Cw, e₁, hCw, H₁⟩ := hS.exists_exp_re_lumpedValue_le hL28 hK hQ'
  obtain ⟨Co, Cω, e₂, hCo, hCω, H₂⟩ := hS.exists_componentFactorExponent_le_of_isAdmissible hL28 hK hQ'
  refine ⟨Cw, max e₁ e₂, hCw, fun eMc c₉ B₈ c₁₀ C₁₄ Cd Mmin ρmin Q heMc hMc hc hb hd hQ hCwQ hsum hlog ↦ ?_⟩
  obtain ⟨a₁, ha₁, H₁⟩ := H₁ ((le_max_left _ _).trans heMc) hMc hc hb hd hQ hCwQ hsum hlog
  obtain ⟨a₂, ha₂, H₂⟩ := H₂ ((le_max_right _ _).trans heMc) hMc hc hb hQ
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun aStar haS haa Kc a M ν M₀ hM hM₀ hp₀ hp₁ hq hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch b hE₁ hβ' hB₀ hκ hκ₀ hE₀c hb0 ↦ ?_⟩
  obtain ⟨C₁, hC₁, γ₁, hγ₁, H₁⟩ := H₁ aStar haS (haa.trans (min_le_left _ _)) a M ν M₀ hM hM₀ hp₀ hp₁ hq hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch b hE₁ hβ' hB₀ hκ hκ₀ hE₀c hb0
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ aStar haS (haa.trans (min_le_right _ _)) a M
  obtain ⟨Cη, hCη, G₁⟩ := a.exists_oldRegionActionBound_le hL1 M hCo hCω (half_pos Q'.δ₂_pos) haS.le
  obtain ⟨Cr, hCr, G₂⟩ := a.exists_relicCount_le L
  obtain ⟨Cn, hCn, G₃⟩ := a.exists_untreatedCost_le hr hG hL1 M hp₀ 0 1 one_pos (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) 0
  have G₄ := a.eventually_forall_log_ref (eventually_ge_atTop 1)
  have G₅ := a.eventually_forall_ref (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)))
  have G₀ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ≤ γ₁ ∧ γ ≤ γ₂ := nhdsWithin_le_nhds ((eventually_le_nhds hγ₁).and (eventually_le_nhds hγ₂))
  obtain ⟨γ₀, hγ₀, ⟨hγ₁', hγ₂'⟩, G₁, G₂, G₃, G₄, G₅⟩ := (eventually_mem_nhdsWithin.and (G₀.and (G₁.and (G₂.and (G₃.and (G₄.and G₅)))))).exists
  refine ⟨C₁ + Cη + B₀ * Cr + Cn, by positivity, γ₀, hγ₀, ?_⟩
  intro S ĝ hadm hSM hγ hdec hL hSL Φ hΦK heMc' hM₂ h𝔱 hκs hΦ hΦB hrc op β hop heM₁ n hk 𝓡 ϱ ϱ' w' hnext hcon' hcoup hTB hTB'
    i i' i'' hi p d hd D R ρ w F hF 𝒜 Q₁ hQ₁ hρ hρ1 hwt hkept hlump hv X hXt hh b' hchain Z hZ y x hx
  subst hSM
  have hs := hΦ.s_eq
  have hg : Φ.s.g = S.coupling := congrArg StepNumbers.g hs
  have hĝ : Φ.s.ĝ = ĝ := congrArg StepNumbers.ĝ hs
  have hx1 := G₄ hadm hγ (n + 1) hk
  have hso := hρ X.1 hXt
  have hXl := ρ.treated_subset hXt
  have hdep : (op (n + 1)).depth = S.depth a ĝ (n + 1) := hop.depth (n + 1) hk _ _ (hs ▸ ParameterSystem.isDepth_stepNumbers hso.isActive.isDepthStart (one_pos.trans_le hx1))
  have hhd : (op (n + 1)).oldOrder (n + 1) + (op (n + 1)).depth = n + 1 := Nat.sub_add_cancel hso.isActive.depth_lt.le
  have hnum : (Φ.c.stageNumbers S.coupling).HasSystemNumbers (n + 1) :=
    ⟨hΦ.κs_eq, fun j _ ↦ rfl, fun j hj ↦ hΦ.ε_eq j (hj.trans hk), fun j hj ↦ hΦ.ϑ_eq j (hj.trans hk)⟩
  -- the old term of the operation
  have hbase := (𝓡.after_isConstructed n le_rfl).isStepDensity
  have ht₀ := hbase.isDensity.term (i n le_rfl)
  have hfresh : ∀ v, ϱ.formed i' = v → v.1.IsDensityTerm Φ.c ϱ.density.couplings Φ.Sp ∧ v.1.HasCountableBoundaryTerms ∧ v.2.StateLocal ∧
      (v.1.label.Separated → ∀ {Y : Finset (Site S.size)} {U : GField G S.size}, Φ.ReadsTermsIn v.1.label v.1.action Y ν.α U →
        ‖v.1.action.regularPartIn ϱ.density.couplings v.1.label (S.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + v.1.action.rPartIn v.1.label (S.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
          ∑ i : Fin (n + 1), E₁ * (1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) * (v.1.layerCount (i + 1) (v.1.label.succ_le_k i) Y : ℝ)) := by
    rintro _ rfl
    exact ⟨hnext.isConstructed.isStepDensity.isDensity.term i', hnext.isConstructed.isStepDensity.countable i', hnext.isConstructed.stateLocal i', hTB i'⟩
  obtain ⟨ht, hcount, hloc, hTB⟩ := hfresh _ hd
  -- the new term
  have hnew : ∀ v, ϱ'.formed i'' = v → v.1.IsDensityTerm Φ.c ϱ.density.couplings Φ.Sp ∧
      (v.1.label.Separated → ∀ {Y : Finset (Site S.size)} {U : GField G S.size}, Φ.ReadsTermsIn v.1.label v.1.action Y ν.α U →
        ‖v.1.action.regularPartIn ϱ.density.couplings v.1.label (S.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + v.1.action.rPartIn v.1.label (S.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
          ∑ i : Fin (n + 1), E₁ * (1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) * (v.1.layerCount (i + 1) (v.1.label.succ_le_k i) Y : ℝ)) := by
    rintro _ rfl
    exact ⟨hcoup ▸ hcon'.isStepDensity.isDensity.term i'', hcoup ▸ hTB' i''⟩
  obtain ⟨hu, hTB'⟩ := hnew _ hv
  -- the labels
  have hsep : (d.formed (Φ.stepFactor ϱ)).1.label.Separated := Label.step_separated _ d.T.hLR (𝓡.separated_after n le_rfl _)
  have hsep' : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q₁ hQ₁).label.Separated := Label.rLabel_separated _ (S.lt_L_mul_R_of_le_L hL (n + 1)) hsep
  have hext := (StepFrame.UntreatedChain.step hk d (Φ.stepFactor ϱ) ht₀ hchain).extendsIn (ℓ := (d.formed (Φ.stepFactor ϱ)).1.label) ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
  have hbody : (d.formed (Φ.stepFactor ϱ)).1.label.bodyDomain X.1 0 ⊆ (D.rNewTerm hL R Φ.c w F hF 𝒜 Q₁ hQ₁).label.Ω (n + 1) := by
    intro z hz
    refine (Label.rLabel_Ω_of_le ρ (S.lt_L_mul_R_of_le_L hL (n + 1)) le_rfl).symm.subset ?_
    by_cases hzX : z ∈ (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1
    · exact mem_union_right _ (ρ.unionSites_subset_region hXt hzX)
    · exact mem_union_left _ (hso.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le 3) hz hzX)
  have hcell := hΦ.cell_le (hadm.stepNumbers.of_ref_le one_pos fun l hl ↦ (G₅ hadm hγ l hl).2.le) le_rfl hκ₀ hE₀c hβ' (by omega) (Nat.succ_le_of_lt hk)
  -- the numbers
  obtain ⟨z, hz⟩ : ∃ z, z = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have G₁ := G₁ hadm hγ hSL rfl (op (n + 1)) (hop.aStar_eq _) (n + 1) hk hso.oldOrder_lt hdep
  have G₂ := G₂ hadm hγ hSL (n + 1) hk
  rw [← hz] at G₁ G₂ hx1
  have hzz : z ^ (4 * a.r + 1) ≤ z ^ (4 * a.r + 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only)
  have hz1 : 0 ≤ z ^ (4 * a.r + 1) := Real.rpow_nonneg (zero_le_one.trans hx1) _
  have hrel : Φ.Sp.relicNumber (n + 1, (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) = relicCount S.toCubeSystem ĝ (n + 1) := (hrc _).trans (by rw [hĝ])
  have hη : 0 ≤ Label.oldRegionActionBound S.toCubeSystem (op (n + 1)) (n + 1) Co Cω (Q'.δ₂ / 2) (S.coupling (n + 1)) := by
    have h1 : 0 ≤ (op (n + 1)).aStar := haS.le.trans_eq (hop.aStar_eq _).symm
    unfold Label.oldRegionActionBound Label.oldRegionFieldBound
    positivity
  -- the relic term at the real arguments
  obtain ⟨c, hc⟩ : ∃ c, c = (d.formed (Φ.stepFactor ϱ)).1.numbersCost Φ.c Φ.s.g op Kc.𝔫.F.γr ((S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) +
      (d.formed (Φ.stepFactor ϱ)).1.boundaryCost Φ.c ((S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) +
      (d.formed (Φ.stepFactor ϱ)).1.cellCost Φ.c ((S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) E₁ β' Φ.s.ĝ := ⟨_, rfl⟩
  have hE : ∀ y ∈ Q₁, ∀ q ∈ (𝒜.relic (n + 1, (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).term.domain {(𝒜.relic (n + 1, (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).cube}
        ((d.formed (Φ.stepFactor ϱ)).1.fluct (D.basePoint y)) (D.rPending hL y), q.2.1 = 1 → BoundaryFamily.IsRealArg G q.1 ((d.formed (Φ.stepFactor ϱ)).1.fluct (D.basePoint y)) q.2.1 q.2.2 →
      (d.formed (Φ.stepFactor ϱ)).1.label.boxHalfFactorAt (op (n + 1)) X.1 (Φ.c.stageNumbers Φ.s.g) ((d.formed (Φ.stepFactor ϱ)).1.data (D.basePoint y)) ≠ 0 ∧
        ENNReal.ofReal (Real.exp ((𝒜.relic (n + 1, (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).term {(𝒜.relic (n + 1, (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).cube}
          q.1 ((d.formed (Φ.stepFactor ϱ)).1.fluct (D.basePoint y)) (D.rPending hL y) q.2.1 q.2.2).re) ≤
          ENNReal.ofReal (Real.exp (c + C₁ * ((op (n + 1)).depth + 1) * z ^ (4 * a.r + 1))) *
            ENNReal.ofReal (Real.exp (-(weightedAction (((d.formed (Φ.stepFactor ϱ)).1.label.oldNbhd X.1 ((op (n + 1)).oldOrder (n + 1)) 0 : Set (Site S.size)).indicator (invCouplingSq Φ.s.g (d.formed (Φ.stepFactor ϱ)).1.action.cutoff (n + 1)))
              (((d.formed (Φ.stepFactor ϱ)).1.label.boxHalfMinimiser (op (n + 1)) X.1 (Φ.c.stageNumbers Φ.s.g) ((d.formed (Φ.stepFactor ϱ)).1.data (D.basePoint y))).extend ((d.formed (Φ.stepFactor ϱ)).1.data (D.basePoint y)).background).toConfig).re)) *
              ∏ q ∈ (d.formed (Φ.stepFactor ϱ)).1.relicsIn X.1, (d.formed (Φ.stepFactor ϱ)).1.relicSup Φ.Sp (d.formed (Φ.stepFactor ϱ)).2 ⟨X.1, hXl⟩ q (((d.formed (Φ.stepFactor ϱ)).2.split (D.basePoint y)).2 ⟨X.1, hXl⟩) := by
    intro y hy q hq hq1 hq2
    obtain ⟨U, 𝒵, c₁, φ, F₁, F₂, F₃, W, V, -, hl, hval⟩ := hlump hρ X.1 hXt y hy q hq hq1 hq2
    have h1 := hl.old_tested
    have h2 := H₁ S ĝ hadm rfl (hγ.trans hγ₁') hdec hL hSL Φ hΦK heMc' hM₂ h𝔱 hκs hΦ hΦB op β hop ht hcount hsep hρ hXt hXl (f := (d.formed (Φ.stepFactor ϱ)).2) (γr := Kc.𝔫.F.γr) (hkept.history y hy) hl (hTB hsep hl.readsOld)
      ((hTB' hsep' hl.readsNew).trans (((D.rNewTerm hL R Φ.c w F hF 𝒜 Q₁ hQ₁).sum_cost_bodyDomain_le_of_last Φ.c hso hbody hE₁ (hcell.1.trans hcell.2) hcell.2)))
    rw [hl.old_eq] at h1 h2
    rw [← hval, ← hz, ← hc] at h2
    exact ⟨h1, h2⟩
  -- the gauge fixings
  have hκ' : ∀ m (hm : m < S.k) (hmn : m < n + 1), (op (n + 1)).oldOrder (n + 1) ≤ m → ∀ V, ENNReal.ofReal (Φ.c.historyTests.𝔱.gaugeFixingWeight m hm (Φ.s.g m) (Φ.c.historyTests.ε m).toReal ((d.formed (Φ.stepFactor ϱ)).1.label.stepGaugePoints X.1 hmn) V) ≤
      ENNReal.ofReal (Real.exp (Cn * z ^ (4 * a.r + 1))) := fun m hm hmn hmo V ↦ by
    have h1 := (G₃ hadm hγ hSL rfl (n + 1) hk m hmn (by rw [← hdep]; exact hmo)).2.2 _ (hso.card_stepGaugePoints_le hmo hmn)
    have h2 : (Φ.c.historyTests.ε m).toReal = S.ε m := (congrArg ENNReal.toReal (hΦ.ε_eq m hm.le)).trans (ENNReal.toReal_ofReal (S.ε_pos m hm.le).le)
    rw [← hz] at h1
    refine ENNReal.ofReal_le_ofReal ((TransportRule.gaugeFixingWeight_le _ _ _ _ V).trans ?_)
    rw [h2, hg]
    exact h1
  have hold := H₂ S ĝ hadm rfl (hγ.trans hγ₂') hSL Φ.c hΦK heMc' hM₂ h𝔱 heM₁ (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label (op (n + 1)) X.1 hnum hsep hso (hop.aStar_eq _) hdep fun j hj ↦ by
    rw [hop.δ'_eq (n + 1) hk, AdmissibleConstants.opThreshold, couplingThreshold, ← logInv_eq_log_zpow, ← hĝ]
    rfl
  rw [← hg] at hold hη G₁
  have hB : 0 ≤ Φ.c.B₀ * Φ.Sp.relicNumber (n + 1, (S.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) := by
    rw [hΦB, hrel]
    exact mul_nonneg hB₀ G₂.1
  have hmain := hchain.bareDensity_treated_le d (Φ.stepFactor ϱ) ht₀ hwt hρ hρ1 hloc hu X hXt rfl (κ := fun _ ↦ ENNReal.ofReal (Real.exp (Cn * z ^ (4 * a.r + 1)))) hκ' Z hZ hext heM₁ hsep ht.cutoff hη hold hB hE y x hx
  refine hmain.trans ?_
  -- the sum of the errors
  have hcard : #(Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1)) = (op (n + 1)).depth := by rw [Nat.card_Ico]; omega
  rw [prod_const, hcard, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hop.aStar_eq (n + 1), hop.aStar_eq ((op (n + 1)).oldOrder (n + 1)), ← hc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
  rw [hΦB, hrel, hĝ, logInv_eq_log_zpow, ← hz]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (op (n + 1)).depth := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  rw [← hm] at G₁ ⊢
  have e1 : C₁ * (m + 1) * z ^ (4 * a.r + 1) ≤ C₁ * (m + 1) * z ^ (4 * a.r + 2) := mul_le_mul_of_nonneg_left hzz (by positivity)
  have e2 : Cη * m * z ^ (4 * a.r + 1) ≤ Cη * (m + 1) * z ^ (4 * a.r + 2) := mul_le_mul (by gcongr; linarith only) hzz hz1 (by positivity)
  have e3 : Cn * m * z ^ (4 * a.r + 1) ≤ Cn * (m + 1) * z ^ (4 * a.r + 2) := mul_le_mul (by gcongr; linarith only) hzz hz1 (by positivity)
  have e4 := mul_le_mul_of_nonneg_left G₂.2 hB₀
  have e5 : 0 ≤ B₀ * Cr * m * z ^ (4 * a.r + 2) := mul_nonneg (by positivity) (hz1.trans hzz)
  linarith only [G₁, e1, e2, e3, e4, e5]

end CoreLean.WilsonLoop

end
