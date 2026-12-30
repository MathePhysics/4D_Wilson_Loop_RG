module

public import CoreLean.WilsonLoop.Core.ChainStepSymm
public import CoreLean.WilsonLoop.Proof.CellEnergy
public import CoreLean.WilsonLoop.Proof.FirstFamilyCoefficients
public import CoreLean.WilsonLoop.Proof.HistoryDensityIsDensity

/-!
# The families of a history are covariant under the isometries of the torus

Core (`BALABAN_CORE.tex`), `def:regular-terms`(iv) for the first family, with `eq:step-torus-identity`: the torus of the tube reads a torus of the chain in other units
(`Scales.IsDilation`), on which the functional of a step is invariant under the isometries of its lattice near `0` (`ChainStepSymm`).  So the step functional of a history
with small couplings is invariant (`ZeroCouplingSetting.exists_stepFunctional_fieldEquiv_history`), and its first families are covariant
(`ParameterConstants.TubeSetting.IsHistoryDensities.isCovariantFamily`).
-/

@[expose] public section

open Filter Topology _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- The invariance under the isometries, read on a lattice with an equal number of points. -/
theorem eventuallyEq_fieldEquiv_of_bondCastEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m')
    {F : (Fin 4 × Site m → V) → ℝ} {F' : (Fin 4 × Site m' → V) → ℝ} (hF : ∀ B, F (B ∘ Site.bondCastEquiv e) = F' B)
    (H : ∀ h : LatticeSymm m', ∀ᶠ B in 𝓝 0, F' (h.fieldEquiv V B) = F' B) (h : LatticeSymm m) : F ∘ h.fieldEquiv V =ᶠ[𝓝 0] F := by
  subst e
  have h1 : F = F' := funext hF
  subst h1
  exact H h

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The step functional of a torus which reads a torus of the chain is invariant** if that of the chain is. -/
theorem DensityConstants.stepFunctional_fieldEquiv {C : CubeSystem} (c : DensityConstants C G) (P : ZeroCouplingSetting G L) {n m : ℕ} (hn : n + 1 ≤ C.k)
    (hS : C.toScales.IsDilation (P.chainScales n m)) (hPe : P.e ≤ C.mT) (hr : c.r = P.r) (ha₀ : c.a₀v = P.K.a₀v) (ha₁ : c.a₁v = P.K.a₁v) {g g' ϑ : ℕ → ℝ} {β : ℕ → ℝ}
    (hg : ∀ i ≤ n, g i = g' i) (hϑ : ∀ i ≤ n, (c.ϑ i).toReal = ϑ i)
    (H : ∀ h : LatticeSymm ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0,
      torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g' β
          (ZeroCouplingSetting.stepCutoff ϑ) (GField.expChart (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) B)) =
        torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g' β
          (ZeroCouplingSetting.stepCutoff ϑ) (GField.expChart B)) (h : LatticeSymm (C.cellNum (n + 1))) :
    c.stepFunctional g β n hn ∘ h.fieldEquiv (LieSpace c.hG) =ᶠ[𝓝 0] c.stepFunctional g β n hn := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  refine eventuallyEq_fieldEquiv_of_bondCastEquiv (hS.cellNum_eq (n + 1)) (F' := fun B => torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
    P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g' β (ZeroCouplingSetting.stepCutoff ϑ) (GField.expChart B)) (fun B => ?_) H h
  have hχ : ∀ i ≤ n, ZeroCouplingSetting.stepCutoff (fun j => (c.ϑ j).toReal) i = ZeroCouplingSetting.stepCutoff ϑ i := fun i hi => by
    simp only [ZeroCouplingSetting.stepCutoff, hϑ i hi]
  have hrr : ∀ {r r' : ℝ} (h : G.IsLogRadius r) (h' : G.IsLogRadius r'), r = r' → ∀ W, torusLevelFunctional h c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ P.K.a₀v P.K.a₁v n hn g' β
      (ZeroCouplingSetting.stepCutoff ϑ) W = torusLevelFunctional h' G.lieInput_of_compactSpace C.toScales c.eMc c.heMc c.minimiser.R₂ P.K.a₀v P.K.a₁v n hn g' β
        (ZeroCouplingSetting.stepCutoff ϑ) W := by
    rintro r _ h h' rfl W
    rfl
  rw [stepFunctional, torusLevelFunctional_congr _ _ _ _ _ _ _ _ _ hn hg (fun _ _ => rfl) hχ, ha₀, ha₁, hrr c.hr P.isLogRadius hr, ← GField.cast_expChart_comp_bondCastEquiv (hS.cellNum_eq (n + 1)) B,
    hS.torusLevelFunctional_cast P.isLogRadius G.lieInput_of_compactSpace hPe Scales.le_mT_torusChain P.R hn _ g' β _ (P.torusMinimiserHyp n m (n + 1)),
    torusLevelFunctional_congr_params P.isLogRadius G.lieInput_of_compactSpace C.toScales c.heMc hPe (R' := P.R)]

/-- **The step functional of a history is invariant under the isometries of the torus near `0`**, for small couplings. -/
theorem ZeroCouplingSetting.exists_stepFunctional_fieldEquiv_history [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ C : PreCouplingConstants L, P.e = C.m → 1 / 2 < C.p₀ → ∃ γ₁ > (0 : ℝ), ∀ ⦃PC : ParameterConstants L⦄,
      PC.toPreCouplingConstants = C → PC.γ ≤ γ₁ → ∀ (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G), S.IsRunData 𝔇 → 𝔇.c.HasPreCouplingNumbers P.K 𝔇.c.eMc → S.Admits →
        ∀ x, S.tube.IsHistory S.K S.k x → ∀ (β : ℕ → ℝ) (j) (hj : j < S.k) (h : LatticeSymm (S.cubeSystem.cellNum (j + 1))),
          𝔇.c.stepFunctional (S.parameterSystem x).coupling β j hj ∘ h.fieldEquiv (LieSpace 𝔇.c.hG) =ᶠ[𝓝 0]
            𝔇.c.stepFunctional (S.parameterSystem x).coupling β j hj := by
  filter_upwards [eventually_torusLevelFunctional_fieldEquiv] with P ⟨ε, hε, hP⟩
  intro C hPe hp₀
  obtain ⟨γ₁, hγ₁, hreg⟩ := C.exists_isStepRegime_history hp₀ hε one_pos
  refine ⟨γ₁, hγ₁, fun PC hPC hγ S 𝔇 hRun hnum hAdm x hx β j hj h => ?_⟩
  have hR := hreg hPC hγ S hx
  have hmT : P.e + 4 ≤ S.mT := by
    have h := S.admits_iff.1 hAdm
    subst hPC
    rw [hPe]
    omega
  have hS : S.cubeSystem.toScales.IsDilation (P.chainScales j (S.mT + S.k - P.e - j - 2)) :=
    ⟨rfl, by
      simp only [chainScales, Scales.torusChain_mT, Scales.torusChain_k, ParameterConstants.TubeSetting.cubeSystem_mT, ParameterConstants.TubeSetting.cubeSystem_k]
      omega⟩
  refine 𝔇.c.stepFunctional_fieldEquiv P hj hS ((Nat.le_add_right P.e 4).trans hmT) hnum.r_eq hnum.a₀v_eq hnum.a₁v_eq (fun i hi => ?_) (fun i hi => ?_)
    (hP _ β _ _ hR.g_pos hR.ϑ_le (fun i => isStepCutoff_stepCutoff (hR.ϑ_pos i)) j _ j le_rfl) h
  · rw [min_eq_left (show i ≤ S.k by omega)]
  · rw [hRun.ϑ_eq]
    change (ENNReal.ofReal ((S.parameterSystem x).ϑ i)).toReal = _
    rw [ENNReal.toReal_ofReal ((S.parameterSystem x).ϑ_pos i (show i ≤ S.k by omega)).le, min_eq_left (show i ≤ S.k by omega)]

/-- **The first families of a history are covariant** if its step functionals are invariant. -/
theorem ParameterConstants.TubeSetting.IsHistoryDensities.isCovariantFamily {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {𝒮 : DensitySpaces N S.cubeSystem} {K₉ ℓr : ℝ} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {D : DensityCouplings N S.cubeSystem}
    (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D) {j : ℕ} (hj : j < S.k)
    (H : ∀ g : LatticeSymm (S.cubeSystem.cellNum (j + 1)), 𝔇.c.stepFunctional (S.parameterSystem x).coupling D.β j hj ∘ g.fieldEquiv (LieSpace 𝔇.c.hG) =ᶠ[𝓝 0]
      𝔇.c.stepFunctional (S.parameterSystem x).coupling D.β j hj) : 𝔇.c.IsCovariantFamily hj (D.E (j + 1) hj) :=
  (h.isStepFamilies j hj).isCovariantFamily (h.coupling_eq ▸ H)

end CoreLean.WilsonLoop

end
