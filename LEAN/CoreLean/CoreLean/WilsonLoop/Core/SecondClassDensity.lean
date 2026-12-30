module

public import CoreLean.WilsonLoop.Core.SecondClassMass
public import CoreLean.WilsonLoop.Core.SecondClassReduction
public import CoreLean.WilsonLoop.Core.UntreatedFactor

/-!
# The masses of the components of the second class from the bound of their densities

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, steps (4), (5): the bound of the masses of the densities of the components of the second class for small couplings, from the pointwise bound of these densities by the function `Φ(f)` of
step (4): `exp(K_Z + B_h(Z) + E_h(Z) + C (N + 1) ℓ^e)` times a Gaussian weight of the outer variables times the density of `Z = Z_h ∩ X`. The other constants are those of the Gaussian integrals of the outer variables and of the coordinates of the stages.

* `StepFrame.Run.isolatedRelics_after`: the relic regions of the labels of a sequence of densities are isolated.
* `StepFrame.Run.HasSecondClassDensityBound`: the bound of the densities.
* `MinimiserConstants.exists_hasSecondClassMass`: the bound of the masses.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

/-- The label of the new term of an operation has isolated relic regions if the old one has. -/
theorem IsOperationTermOf.isolatedRelics {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams} {s : LumpedNumbers} {D₀ : DensityCouplings N C} {t u : FormedTerm C G n} {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice}
    (h : Φ.IsOperationTermOf hL K op s D₀ t r ρ u) (ht : t.1.label.IsolatedRelics) : u.1.label.IsolatedRelics := by
  obtain ⟨D, w, F, hF, 𝒜, S, hS, -, -, -, rfl⟩ := h
  exact Label.rLabel_isolatedRelics ρ (C.lt_L_mul_R_of_le_L hL n) ht

/-- **The relic regions of the labels of a sequence of densities are isolated** (Core, `def:treated-components`(v)). -/
theorem Run.isolatedRelics_after {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) :
    ∀ j (hj : j ≤ n) (i : (𝓡.after j hj).density.Index), ((𝓡.after j hj).density.term i).label.IsolatedRelics
  | 0, hj, i => fun r hr ↦ absurd (((𝓡.after 0 hj).density.term i).label.relic_scale r hr) (by omega)
  | j + 1, hj, i => by
    obtain ⟨p, -, -, hp⟩ := (𝓡.isOperationOf j hj).exists_part i
    obtain ⟨π, hπ, -⟩ := (𝓡.isStepOf j hj).exists_index
    refine hp.isolatedRelics ?_
    obtain ⟨d, hd⟩ := hπ p.1
    rw [hd]
    exact Label.step_isolatedRelics _ d.T.hLR (isolatedRelics_after 𝓡 j (Nat.le_of_succ_le hj) _)

/-- **The bound of the density of a component of the second class** (Core, the proof of `lem:second-class-factor`, step (4)), for the density `ϱ'` which the operation forms from the fresh density `ϱ` of the order `n + 1` after the sequence `𝓡`: the density
of the component `X` in the new term, with the numbers `e^Ĉ` of its relic regions and without the factor `e^{-a_X}`, is at most `exp(K(X) + B(X) + E(X) + C (N + 1) ℓ^e)`, with the numbers of `def:relative-factor` for `X` in the term before the operation and `N` the depth of the operation, times `exp(-(γ/8) ∑_j ∑_b tr A'_j(b)²)` times
the density of the component `Z = Z_h ∩ X` of the term of the order `h` in the lineage, at the field `b` of this term under the field of the new term. -/
def Run.HasSecondClassDensityBound {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le)
    (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' γ CR e : ℝ) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) : Prop :=
  ∀ (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) (i' : ϱ.density.Index) (i'' : ϱ'.density.Index), 𝓡.IsLineage i →
    ∀ (p : ((𝓡.after n le_rfl).formed (i n le_rfl)).1.label.StepTermIndex hk) (d : Φ.StepTermData hk K (𝓡.after n le_rfl).density.couplings ((𝓡.after n le_rfl).formed (i n le_rfl)) p), ϱ.formed i' = d.formed (Φ.stepFactor ϱ) →
      ∀ (D : (d.formed (Φ.stepFactor ϱ)).2.ROperationData (op (n + 1))) (r : Finset (C.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : (d.formed (Φ.stepFactor ϱ)).1.label.RChoice)
        (w : (d.formed (Φ.stepFactor ϱ)).2.RWeights (op (n + 1)) ρ) (F : (d.formed (Φ.stepFactor ϱ)).2.RSpace (op (n + 1)) hL ρ → ℂ) (hF : Measurable F)
        (𝒜 : TermAction N C (ROperationData.RPending (d.formed (Φ.stepFactor ϱ)).2 (op (n + 1)) ρ)) (S : Set ((d.formed (Φ.stepFactor ϱ)).2.RSpace (op (n + 1)) hL ρ)) (hS : MeasurableSet S),
        ρ.TreatsSmallOld (op (n + 1)).toOperationParams → ρ.first = ∅ → D.IsOperationWeights hL r (Φ.c.stageNumbers Φ.s.g) s₀ w → D.IsKept hL 𝒜 S → D.IsLumped hL Φ s₀ K.𝔫.F.γr ϱ.density.couplings r 𝒜 S →
        ϱ'.formed i'' = ⟨D.rNewTerm hL r Φ.c w F hF 𝒜 S hS, D.rNewForm hL r Φ.c w F hF 𝒜 S hS⟩ →
        ∀ X : (D.rNewTerm hL r Φ.c w F hF 𝒜 S hS).label.largeComponents, X.1 ∈ ρ.treated → ∀ (hh : (op (n + 1)).oldOrder (n + 1) ≤ n) (b : ((𝓡.after n le_rfl).formed (i n le_rfl)).1.Field → ((𝓡.after _ hh).formed (i _ hh)).1.Field),
          Φ.UntreatedChain hL K ((C.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) ((𝓡.after _ hh).formed (i _ hh)) ((𝓡.after n le_rfl).formed (i n le_rfl)) b →
          ∀ Z : ((𝓡.after _ hh).formed (i _ hh)).1.label.largeComponents,
            (C.pi _ ((𝓡.after _ hh).formed (i _ hh)).1.label.ord_le).unionSites Z.1 = (d.formed (Φ.stepFactor ϱ)).1.label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1 →
            ∀ (y : (d.formed (Φ.stepFactor ϱ)).2.RSpace (op (n + 1)) hL ρ) (x : ((𝓡.after n le_rfl).formed (i n le_rfl)).1.stepTermField Φ.c ((𝓡.after n le_rfl).formed (i n le_rfl)).2 d.T p.region p.R p.newΛ), x = D.basePoint y →
              (D.rNewTerm hL r Φ.c w F hF 𝒜 S hS).bareDensity Φ.c Φ.Sp (D.rNewForm hL r Φ.c w F hF 𝒜 S hS) X y (y.2 X) ≤
                ENNReal.ofReal (Real.exp ((d.formed (Φ.stepFactor ϱ)).1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) +
                    (d.formed (Φ.stepFactor ϱ)).1.boundaryCost Φ.c ((C.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) +
                    (d.formed (Φ.stepFactor ϱ)).1.cellCost Φ.c ((C.pi (n + 1) (d.formed (Φ.stepFactor ϱ)).1.label.ord_le).unionSites X.1) E₁ β' Φ.s.ĝ + CR * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e)) *
                  ((d.formed (Φ.stepFactor ϱ)).1.label.outerGauss X.1 γ ((op (n + 1)).oldOrder (n + 1)) (n + 1) ((d.formed (Φ.stepFactor ϱ)).1.fluct x) *
                    ((𝓡.after _ hh).formed (i _ hh)).1.massDensity Φ.c Φ.Sp ((𝓡.after _ hh).formed (i _ hh)).2 heM₁ (2 * (op ((op (n + 1)).oldOrder (n + 1))).aStar) Φ.s.g Z
                      (b (oldPoint ((𝓡.after n le_rfl).formed (i n le_rfl)).2 p.region (stepTermFibre x) (stepTermVout x)))
                      ((((𝓡.after _ hh).formed (i _ hh)).2.split (b (oldPoint ((𝓡.after n le_rfl).formed (i n le_rfl)).2 p.region (stepTermFibre x) (stepTermVout x)))).2 Z))

end StepFrame

variable [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The masses of the densities of the components of the second class** (Core, the proof of `lem:second-class-factor`, steps (4), (5)) for small couplings, from the bound of the densities. The constant `C` of the bound of the masses is that of
the densities with the constants of the Gaussian integrals of the outer variables and of the coordinates of the stages, whose logarithms are at most a multiple of `ℓ^e`, `e = 4r + 2`, at every step. -/
theorem MinimiserConstants.exists_hasSecondClassMass (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) {cst : ℝ} (hcst : 0 < cst) (hcK : K.IsStageConstant hr hG cst) (Kc : StepConsts G) {aStar : ℝ} (hac : 2 * aStar ≤ cst) (a : AdmissibleConstants) (M : ℕ)
    (hp₀ : 0 < a.p₀) {E₁ β' B₀ κ κ₀ E₀c cθ ch M₀ γ CR : ℝ} (hE₁ : 0 ≤ E₁) (hB₀ : 0 ≤ B₀) (hβ' : 0 < β') (hκ₀ : 8 < κ₀) (hE₀c : 0 ≤ E₀c) (hγW : 0 < γ) (hCR : 0 ≤ CR) :
    ∃ CM ≥ (0 : ℝ), ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (Φ : StepFrame S.toCubeSystem G),
      (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → Φ.c.eMc ≤ S.eM₂ → Φ.c.historyTests.UsesMeanTransports → S.κs ≤ 1 / 4 →
      Φ.IsFor (S.stepNumbers ĝ) κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → ∀ (op : ℕ → ROperationParams) (β : ℝ), Φ.IsOperationNumbers op a.thresholdData β M₀ aStar →
      ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (hk : n < S.k) (s₀ : LumpedNumbers) (𝓡 : Φ.Run op hL s₀ Kc n hk.le) (ϱ ϱ' : IndexedDensity S.toCubeSystem G (n + 1) hk), 𝓡.IsNext hk ϱ →
        𝓡.HasSecondClassDensityBound heM₁ E₁ β' γ CR (4 * a.r + 2) ϱ ϱ' → 𝓡.HasSecondClassMass heM₁ E₁ β' CM (4 * a.r + 2) ϱ ϱ' := by
  classical
  have hL1 : 1 < L := by omega
  obtain ⟨A, hA⟩ : ∃ A, A = stageBondConst hG r L := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ one_le_stageBondConst hG r L
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁, G₁⟩ := a.exists_untreatedCost_le hr hG hL1 M hp₀ Kc.𝔫.F.γr γ hγW (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (Module.finrank ℝ (GaugeGroup.LieSpace hG))
  obtain ⟨C₂, hC₂, G₂⟩ := a.exists_untreatedCost_le hr hG hL1 M hp₀ Kc.𝔫.F.γr (8 * Real.pi / A ^ 2) (by positivity) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) 1
  obtain ⟨CE, hCE⟩ : ∃ x, x = max 0 (cellConst L β' a.cg E₀c κ₀) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃, G₅⟩ := a.exists_untreatedCost_le hr hG hL1 M hp₀ Kc.𝔫.F.γr γ hγW hB₀ hE₁ (hCE ▸ le_max_left _ _ : 0 ≤ CE) 0
  have hsq : Real.sqrt (8 * Real.pi / (8 * Real.pi / A ^ 2)) = A := by
    rw [div_div_cancel₀ (by positivity), Real.sqrt_sq hA0.le]
  rw [hsq] at G₂
  have G₃ := a.eventually_forall_log_ref (Filter.eventually_ge_atTop 1)
  have G₄ := a.eventually_forall_ref ((tendsto_couplingThreshold a.A₁ a.p₁).eventually (ge_mem_nhds (lt_min hcst (div_pos (fluctCoordRadius_pos hr.pos (by omega : 0 < L)) (mul_pos (by norm_num : (0 : ℝ) < 5) hπ)))))
  have G₆ := a.eventually_forall_ref (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)))
  obtain ⟨γ₀, hγ₀, G₁, G₂, G₃, G₄, G₅, G₆⟩ := (eventually_mem_nhdsWithin.and (G₁.and (G₂.and (G₃.and (G₄.and (G₅.and G₆)))))).exists
  refine ⟨CR + C₃ + (C₁ + C₂), by positivity, γ₀, hγ₀, ?_⟩
  intro S ĝ hadm hSM hγ hL hSL Φ hΦK hM₂ h𝔱 hκs hΦ hΦB op β hop heM₁ n hk s₀ 𝓡 ϱ ϱ' hnext hrel i i' i'' hi hi' R ρ hρ hρ1 hu X hX hXt
  subst hSL hSM
  have G₁ := G₁ hadm hγ rfl rfl (n + 1) hk
  have G₂ := G₂ hadm hγ rfl rfl (n + 1) hk
  have G₅ := G₅ hadm hγ rfl rfl (n + 1) hk
  have G₆ := G₆ hadm hγ
  have hx1 := G₃ hadm hγ (n + 1) hk
  have G₄ := G₄ hadm hγ
  have hs := hΦ.s_eq
  have hg : Φ.s.g = S.coupling := congrArg StepNumbers.g hs
  have hĝ : Φ.s.ĝ = ĝ := congrArg StepNumbers.ĝ hs
  have hrc : Φ.c.r = r := congrArg Sigma.fst hΦK
  -- the component and its chain
  have hso := hρ X.1 hXt
  have hw : ∀ j < S.k, 8 ≤ (op (j + 1)).width := fun j hj ↦ by
    rw [hop.width_eq j hj]
    have := le_max_right ⌈(StepFrame.operationWidth op j * S.R j : ℚ) / (S.L * S.R (j + 1))⌉₊ 10
    omega
  obtain ⟨hh, hext, b, hchain⟩ := StepFrame.Run.exists_untreatedChain_after hi hi' hw hX
  obtain ⟨Y, hYm, hY⟩ := hso.exists_component le_rfl hso.oldOrder_lt hext
  refine ⟨hh, ⟨Y, hYm⟩, hY, ?_⟩
  have hdep : (op (n + 1)).depth = S.depth a ĝ (n + 1) := hop.depth (n + 1) hk _ _ (hs ▸ ParameterSystem.isDepth_stepNumbers hso.isActive.isDepthStart (one_pos.trans_le hx1))
  have hhd : (op (n + 1)).oldOrder (n + 1) + (op (n + 1)).depth = n + 1 := Nat.sub_add_cancel hso.isActive.depth_lt.le
  have hhm : ∀ m, (op (n + 1)).oldOrder (n + 1) ≤ m → n + 1 - S.depth a ĝ (n + 1) ≤ m := fun m hm ↦ by
    rw [← hdep]
    exact hm
  -- the numbers of the stages
  have hδ : ∀ j ≤ S.k, (op (n + 1)).δ' j ≤ min cst (fluctCoordRadius r S.L / (5 * Real.pi)) := fun j hj ↦ by
    have h : (op (n + 1)).δ' j = couplingThreshold a.A₁ a.p₁ (ĝ j) := by
      rw [hop.δ'_eq (n + 1) hk, couplingThreshold, ← logInv_eq_log_zpow, ← hĝ]
      rfl
    exact h ▸ G₄ j hj
  have hN : K.IsStageNumbers hr hG Φ.c.eMc cst (Φ.c.stageNumbers Φ.s.g) (op (n + 1)) (n + 1) :=
    { minimiserSetting := (Φ.c.minimiserSetting_of_sigma_eq hK hΦK hM₂ Φ.s.g).2
      usesMeanTransports := h𝔱
      κs_pos := S.κs_pos.trans_eq hΦ.κs_eq.symm
      κs_le := (le_of_eq hΦ.κs_eq).trans hκs
      two_mul_aStar_le := (hop.aStar_eq (n + 1)).symm ▸ hac
      δ'_le := fun hm ↦ (hδ _ (hm.le.trans hk)).trans (min_le_left _ _)
      δ'_le_radius := fun hm ↦ (hδ _ (hm.le.trans hk)).trans ((min_le_right _ _).trans_eq (by rw [← hrc]; rfl))
      g_pos := fun hm ↦ (hg ▸ hadm.coupling_pos (hm.le.trans hk) : 0 < Φ.s.g _) }
  -- the constants
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hx] at G₁ G₂ G₅ hx1
  have hxe : 0 ≤ x ^ (4 * a.r + 1) := Real.rpow_nonneg (zero_le_one.trans hx1) _
  have hxx : x ^ (4 * a.r + 1) ≤ x ^ (4 * a.r + 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only)
  obtain ⟨B₁, hB₁⟩ : ∃ y, y = C₁ * x ^ (4 * a.r + 1) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ y, y = C₂ * x ^ (4 * a.r + 1) := ⟨_, rfl⟩
  rw [← hB₁] at G₁
  rw [← hB₂] at G₂
  obtain ⟨B₃, hB₃⟩ : ∃ y, y = C₃ * x ^ (4 * a.r + 1) := ⟨_, rfl⟩
  rw [← hB₃] at G₅
  have hcell : ∀ j ≤ n + 1, 0 ≤ 1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 j, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 j, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ CE := fun j hj ↦ by
    have h := hΦ.cell_le (hadm.stepNumbers.of_ref_le one_pos fun l hl ↦ (G₆ l hl).2.le) le_rfl hκ₀ hE₀c hβ' hL1 (hj.trans hk)
    exact ⟨h.1, h.2.trans (hCE ▸ le_max_right _ _)⟩
  have hbn : ∀ m, ∃ bn : ℝ, (op (n + 1)).oldOrder (n + 1) ≤ m → m < n + 1 → 0 ≤ bn ∧ (∀ (hm : m < S.k) (q : (S.s (m + 1) hm).Idx) (Ω Λ : Finset (Site S.size)),
        |CoreTerm.stepNumber Φ.c Φ.s.g Kc.𝔫.F.γr hm q Ω Λ - CoreTerm.stepNumber Φ.c Φ.s.g Kc.𝔫.F.γr hm q univ univ| ≤ bn * #((S.cells (m + 1) hm).pointsIn ((S.s (m + 1) hm).sites q))) ∧
      (81 * bn + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4 ≤ B₃ := fun m ↦ by
    by_cases h : (op (n + 1)).oldOrder (n + 1) ≤ m ∧ m < n + 1
    · obtain ⟨bn, h1, h2, h3⟩ := (G₅ m h.2 (hhm m h.1)).1 Φ.c (hΦ.ε_eq m (h.2.le.trans hk))
      exact ⟨bn, fun _ _ ↦ ⟨h1, hg ▸ h2, hΦB ▸ h3⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose bn hbn using hbn
  obtain ⟨⟨p, d, hd⟩, -, -⟩ := hi'.exists_formed
  have hrel := hrel i i' i'' hi p d hd
  have hsl : (ϱ.formed i').2.StateLocal := hnext.isConstructed.stateLocal i'
  have key : ∀ (u v : FormedTerm S.toCubeSystem G (n + 1)) (_ : u = d.formed (Φ.stepFactor ϱ)) (_ : ϱ'.formed i'' = v) (R : Finset (S.pi (n + 1) u.1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : u.1.label.RChoice),
      ρ.TreatsSmallOld (op (n + 1)).toOperationParams → ρ.first = ∅ → u.2.StateLocal → Φ.IsOperationTermOf hL Kc op s₀ ϱ.density.couplings u R ρ v → ∀ X : v.1.label.largeComponents, X.1 ∈ ρ.treated →
      u.1.label.ExtendsIn ((𝓡.after _ hh).formed (i _ hh)).1.label ((S.pi (n + 1) hk).unionSites X.1) → Φ.UntreatedChain hL Kc ((S.pi (n + 1) hk).unionSites X.1) ((𝓡.after _ hh).formed (i _ hh)) ((𝓡.after n le_rfl).formed (i n le_rfl)) b →
      (S.pi _ (hh.trans hk.le)).unionSites Y = u.1.label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (S.pi (n + 1) hk).unionSites X.1 →
      leastMass v.2 (op (n + 1)) X (v.1.bareDensity Φ.c Φ.Sp v.2 X) ≤
        Φ.factor op Kc heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) ⟨Y, hYm⟩ * ENNReal.ofReal (Real.exp ((CR + C₃ + (C₁ + C₂)) * ((op (n + 1)).depth + 1) * x ^ (4 * a.r + 2))) := by
    rintro u v rfl hv R ρ hρ hρ1 hf ⟨D, w, F, hF, 𝒜, Q, hQ, hwt, hkept, hlump, rfl⟩ X hXt hA' hchain hY
    -- the costs of `X` against those of the old region
    have hXs := hρ X.1 hXt
    have ht := (𝓡.after_isConstructed n le_rfl).isStepDensity.isDensity.term (i n le_rfl)
    have hcosts := (StepFrame.UntreatedChain.step hk d (Φ.stepFactor ϱ) ht hchain).costs_le (op := op) hXs rfl le_rfl le_rfl (.refl _ _) (hΦB ▸ hB₀) hE₁ hcell (fun m h1 h2 ↦ (hbn m h1 h2).1) (fun m hm h1 h2 ↦ (hbn m h1 h2).2.1 hm)
      ⟨X.1, hXs.mem_largeComponents⟩ (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hXs.mem_largeComponents)).symm ⟨Y, hYm⟩ hY
    have hsum := sum_le_card_nsmul (Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1)) _ B₃ fun m hm ↦ (hbn m (mem_Ico.1 hm).1 (mem_Ico.1 hm).2).2.2
    rw [show #(Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1)) = (op (n + 1)).depth by rw [Nat.card_Ico]; omega, nsmul_eq_mul] at hsum
    have hlog : logInv (Φ.s.ĝ (n + 1)) ^ (4 * a.r + 2) = x ^ (4 * a.r + 2) := by rw [hĝ, logInv_eq_log_zpow, ← hx]
    have hB₃0 : 0 ≤ B₃ := hB₃ ▸ mul_nonneg hC₃ hxe
    have hcost' := add_le_add_left (hcosts.trans (add_le_add_right hsum _)) (CR * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ (4 * a.r + 2))
    have hfac : ∀ z : ℝ, z + (op (n + 1)).depth * B₃ + CR * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ (4 * a.r + 2) ≤ z + (CR + C₃) * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ (4 * a.r + 2) := fun z ↦ by
      rw [hlog]
      have h1 : (op (n + 1)).depth * B₃ = C₃ * (op (n + 1)).depth * x ^ (4 * a.r + 1) := by rw [hB₃]; ring
      have h2 : 0 ≤ C₃ * x ^ (4 * a.r + 2) := mul_nonneg hC₃ (hxe.trans hxx)
      have h3 := mul_le_mul_of_nonneg_left hxx (by positivity : 0 ≤ C₃ * (op (n + 1)).depth)
      linarith only [h1, h2, h3]
    refine (hchain.leastMass_bareDensity_treated_le d (Φ.stepFactor ϱ) ((𝓡.after_isConstructed n le_rfl).isStepDensity.isDensity.term (i n le_rfl)) hwt X hXt (by rw [hρ1]; exact notMem_empty _) rfl hN hcK (hρ X.1 hXt)
      (Label.step_isolatedRelics _ d.T.hLR (𝓡.isolatedRelics_after n le_rfl _)) hf (d.hasAveragedData_formed (𝓡.hasAveragedData_after n le_rfl _) _) ((𝓡.after_isConstructed _ hh).stateLocal _) hA'
      hγW (σ := fun _ ↦ ENNReal.ofReal (Real.exp B₁)) (fun m h1 h2 q hq ↦ ENNReal.ofReal_le_ofReal ((G₁ m h2 (hhm m h1)).2.1 q hq))
      ⟨Y, hYm⟩ hY heM₁ (2 * (op ((op (n + 1)).oldOrder (n + 1))).aStar) (op ((op (n + 1)).oldOrder (n + 1))) (fun y z hz ↦ (hrel D R ρ w F hF 𝒜 Q hQ hρ hρ1 hwt hkept hlump hv X hXt hh b hchain ⟨Y, hYm⟩ hY y z hz).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hcost'.trans (hfac _)))) le_rfl))).trans ?_
    have hcard : #(Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1)) = (op (n + 1)).depth := by rw [Nat.card_Ico]; omega
    have hκ : ∏ _m ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), ENNReal.ofReal (Real.exp B₁) = ENNReal.ofReal (Real.exp ((op (n + 1)).depth * B₁)) := by
      rw [prod_const, hcard, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have hst : ∏ m ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), ENNReal.ofReal (stageBondConst (Φ.c.stageNumbers Φ.s.g).cubeTest.hG (Φ.c.stageNumbers Φ.s.g).cubeTest.r S.L) ^ (8 * (100 ^ 4 * (S.L * (S.M * S.R (m + 1))) ^ 4)) ≤
        ENNReal.ofReal (Real.exp ((op (n + 1)).depth * B₂)) := by
      refine (prod_le_prod (g := fun _ ↦ ENNReal.ofReal (Real.exp B₂)) fun m hm ↦ ?_).trans_eq ?_
      · have hc : stageBondConst (Φ.c.stageNumbers Φ.s.g).cubeTest.hG (Φ.c.stageNumbers Φ.s.g).cubeTest.r S.L = A := by
          rw [hA, ← hrc]
          rfl
        have h := (G₂ m (mem_Ico.1 hm).2 (hhm m (mem_Ico.1 hm).1)).2.1 _ le_rfl
        rw [one_mul] at h
        rw [hc, ← ENNReal.ofReal_pow hA0.le]
        exact ENNReal.ofReal_le_ofReal h
      · rw [prod_const, hcard, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    rw [hκ]
    refine (mul_le_mul' le_rfl (mul_le_mul' hst le_rfl)).trans ?_
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, hĝ, logInv_eq_log_zpow, ← hx]
    have hfin : ENNReal.ofReal (Real.exp ((CR + C₃) * ((op (n + 1)).depth + 1) * x ^ (4 * a.r + 2))) * (ENNReal.ofReal (Real.exp ((op (n + 1)).depth * B₂)) * ENNReal.ofReal (Real.exp ((op (n + 1)).depth * B₁))) ≤
        ENNReal.ofReal (Real.exp ((CR + C₃ + (C₁ + C₂)) * ((op (n + 1)).depth + 1) * x ^ (4 * a.r + 2))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : 0 ≤ (C₁ + C₂) * x ^ (4 * a.r + 2) := mul_nonneg (by positivity) (hxe.trans hxx)
      have h2 := mul_le_mul_of_nonneg_left hxx (by positivity : 0 ≤ (C₁ + C₂) * (op (n + 1)).depth)
      rw [hB₁, hB₂]
      linarith only [h1, h2]
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl (Φ.factor op Kc heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) ⟨Y, hYm⟩)) hfin)
    unfold StepFrame.factor relativeFactor
    rw [hĝ]
    ring
  have h := key (ϱ.formed i') (ϱ'.formed i'') hd rfl R ρ hρ hρ1 hsl hu X hXt hext hchain hY
  rw [hĝ, logInv_eq_log_zpow, ← hx]
  exact h

end CoreLean.WilsonLoop

end
