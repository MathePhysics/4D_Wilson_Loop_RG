module

public import CoreLean.WilsonLoop.Core.CreditRunOperation
public import CoreLean.WilsonLoop.Core.SecondClassFactor

/-!
# The factors of the components of the second class from the masses of their densities

The conclusion of `lem:second-class-factor` (Core, `BALABAN_CORE.tex`) follows from the bound of the mass of the density of a component of the second class with its relic term, but without its action: the steps (4) and (5) of the proof bound this mass
by `exp(C N ℓ^{4r+2})` times the factor of the old region (the exponent is that of `SecondClassDensitySmall`).

* `StepFrame.Run.HasSecondClassMass`: the bound of the masses.
* `MinimiserConstants.exists_hasSecondClassFactors`: the factors from the masses.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The masses of the densities of the components of the second class** (Core, the proof of `lem:second-class-factor`, steps (4), (5)), for the density `ϱ'` which the operation forms from the fresh density `ϱ` of the order `n + 1` after the sequence
`𝓡`: with the notation of `StepFrame.Run.HasSecondClassFactors`, the density of `X` with the numbers of its relic regions and without the factor `e^{-a_X}` has at most the mass `𝔗^rel_h(Z_h ∩ X) exp(C (N + 1) ℓ^e)`, `N` the depth of the operation. -/
def StepFrame.Run.HasSecondClassMass {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le)
    (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' CM e : ℝ) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) : Prop :=
  ∀ (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) (i' : ϱ.density.Index) (i'' : ϱ'.density.Index), 𝓡.IsLineage i → Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i' →
    ∀ (r : Finset (C.pi (n + 1) (ϱ.formed i').1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : (ϱ.formed i').1.label.RChoice), ρ.TreatsSmallOld (op (n + 1)).toOperationParams → ρ.first = ∅ →
      Φ.IsOperationTermOf hL K op s₀ ϱ.density.couplings (ϱ.formed i') r ρ (ϱ'.formed i'') → ∀ X : (ϱ'.density.term i'').label.largeComponents, X.1 ∈ ϱ.oldComponents (op (n + 1)) i' → X.1 ∈ ρ.treated →
        ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n, ∃ Y : ((𝓡.after _ hh).density.term (i _ hh)).label.largeComponents,
          (C.pi _ (hh.trans hk.le)).unionSites Y.1 = (ϱ.density.term i').label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X.1 ∧
          leastMass (ϱ'.form i'') (op (n + 1)) X ((ϱ'.density.term i'').bareDensity Φ.c Φ.Sp (ϱ'.form i'') X) ≤
            Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) Y * ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e))

variable [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The factors of the components of the second class** (Core, `lem:second-class-factor`), with the exponent `p_⋆ = 2p₁ - 14r > 4r + 1`, for every number `c_⋆` and small couplings, from the bound of the masses. -/
theorem MinimiserConstants.exists_hasSecondClassFactors (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {cl Cα δl : ℝ}
    (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) (Kc : StepConsts G) {aStar : ℝ} (haS : 0 ≤ aStar) (hac : 2 * aStar ≤ cl) (haa : 2 * aStar ≤ K.a₁v) (a : AdmissibleConstants) (M : ℕ) (hp₀ : 0 < a.p₀) (hq₁ : 0 ≤ a.q₁)
    (hp : 18 * a.r + 1 < 2 * a.p₁) {E₁ β' B₀ κ κ₀ E₀c cθ ch M₀ cstar CM : ℝ} (hE₁ : 0 ≤ E₁) (hB₀ : 0 ≤ B₀) (hβ' : 0 < β') (hκ₀ : 8 < κ₀) (hE₀c : 0 ≤ E₀c) (hM₀ : 0 < M₀) (hcs : 0 ≤ cstar) (hCM : 0 ≤ CM) :
    ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (Φ : StepFrame S.toCubeSystem G),
      (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ S.eM₂ → Φ.c.historyTests.UsesMeanTransports → S.κs ≤ 1 / 4 →
      Φ.IsFor (S.stepNumbers ĝ) κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → ∀ (op : ℕ → ROperationParams) (β : ℝ), Φ.IsOperationNumbers op a.thresholdData β M₀ aStar →
      ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (hk : n < S.k) (s₀ : LumpedNumbers) (𝓡 : Φ.Run op hL s₀ Kc n hk.le) (ϱ ϱ' : IndexedDensity S.toCubeSystem G (n + 1) hk) (w : ℕ), 𝓡.IsNext hk ϱ → Φ.IsConstructed w ϱ' →
        𝓡.HasSecondClassMass heM₁ E₁ β' CM (4 * a.r + 2) ϱ ϱ' → 𝓡.HasSecondClassFactors heM₁ E₁ β' cstar (2 * a.p₁ - 14 * a.r) ϱ ϱ' := by
  obtain ⟨γ₁, hγ₁, G₁⟩ := MinimiserConstants.exists_secondClass_factor_le hL28 hK hMc hb hlp Kc haS hac haa a M hp₀ hq₁ hp (cθ := cθ) (ch := ch) (κ := κ) hE₁ hB₀ hβ' hκ₀ hE₀c hM₀ (add_pos_of_nonneg_of_pos hcs one_pos)
  obtain ⟨γ₀, hγ₀, hγ₀₁, G₂, G₃⟩ := (eventually_mem_nhdsWithin.and ((Filter.eventually_mem_set.2 (Ioc_mem_nhdsGT hγ₁)).and ((a.exists_depth_mul_le (by omega : 1 < L) (e := 4 * a.r + 1) (by linarith only [a.two_le_r]) (by linarith only [hp]) hCM one_pos).and (a.eventually_forall_log_ref (eventually_ge_atTop 1))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hadm hSM hγ hL hSL Φ hΦK heMc hM₂ h𝔱 hκs hΦ hΦB op β hop heM₁ n hk s₀ 𝓡 ϱ ϱ' w hnext hϱ' hmass i i' i'' hi hi' R ρ hρ hρ1 hu X hX hXt ↦ ?_⟩
  obtain ⟨hh, Y, hY, hm⟩ := hmass i i' i'' hi hi' R ρ hρ hρ1 hu X hX hXt
  refine ⟨hh, Y, hY, ?_⟩
  have hav : (ϱ.formed i').1.HasAveragedData Φ.c.hr := by
    obtain ⟨p, d, hd⟩ : ∃ p, Φ.IsStepTermOf hk Kc _ _ _ p (ϱ.formed i') := ⟨_, hi'.choose_spec.1⟩
    rw [hd]
    exact d.hasAveragedData_formed (𝓡.hasAveragedData_after n le_rfl _) _
  have hrel : ∀ q ∈ (ϱ.formed i').1.label.relics, q.1 < n + 1 := fun q hq ↦
    lt_of_le_of_ne ((ϱ.formed i').1.label.relic_scale q hq).2 fun h1 ↦ notMem_empty q (hnext.isStepOf.relicsAt_eq_empty i' ▸ Label.mem_relicsAt.2 ⟨hq, h1⟩)
  have hso := hρ X.1 hXt
  have hx1 := G₃ hadm hγ (n + 1) hk
  have hdep : (op (n + 1)).depth = S.depth a ĝ (n + 1) := hop.depth (n + 1) hk _ _ (hΦ.s_eq ▸ ParameterSystem.isDepth_stepNumbers hso.isActive.isDepthStart (one_pos.trans_le hx1))
  have hĝ : Φ.s.ĝ = ĝ := congrArg StepNumbers.ĝ hΦ.s_eq
  refine (G₁ S ĝ hadm hSM (hγ.trans hγ₀₁.2) hL hSL Φ hΦK heMc hM₂ h𝔱 hκs hΦ hΦB op β hop heM₁ n hk s₀ _ hav hrel hρ hu (hϱ'.isStepDensity.isDensity.term i'').cutoff X hXt (by rw [hρ1]; exact notMem_empty _)).trans ?_
  refine (mul_le_mul' le_rfl hm).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h2 := G₂ hadm hγ hSL (n + 1) hk
  rw [hĝ, logInv_eq_log_zpow, hdep]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hx] at h2 hx1 ⊢
  -- one power of `ℓ` more: the gain has the exponent `p_⋆ + 1`, the mass `4r + 2`
  have hx0 : 0 < x := one_pos.trans_le hx1
  have e1 : x ^ (2 * a.p₁ - 14 * a.r + 1) = x ^ (2 * a.p₁ - 14 * a.r) * x := Real.rpow_add_one hx0.ne' _
  have e2 : x ^ (4 * a.r + 2) = x ^ (4 * a.r + 1) * x := by rw [← Real.rpow_add_one hx0.ne', add_assoc, one_add_one_eq_two]
  have h3 : 0 ≤ ((S.depth a ĝ (n + 1) : ℝ) + 1) * (CM * x ^ (4 * a.r + 1)) * x := mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hCM (Real.rpow_nonneg hx0.le _))) hx0.le
  have h4 : (0 : ℝ) ≤ S.depth a ĝ (n + 1) * x := mul_nonneg (Nat.cast_nonneg _) hx0.le
  have h5 := mul_le_mul_of_nonneg_right h2 hx0.le
  have h6 : cstar * x ^ (2 * a.p₁ - 14 * a.r) ≤ cstar * (x ^ (2 * a.p₁ - 14 * a.r) * x) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hx1) hcs
  rw [e1, e2]
  linarith only [h3, h4, h5, h6, hx0]

end CoreLean.WilsonLoop

end
