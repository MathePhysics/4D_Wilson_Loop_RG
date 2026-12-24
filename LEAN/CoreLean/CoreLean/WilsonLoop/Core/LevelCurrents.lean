module

public import CoreLean.WilsonLoop.Core.CurrentDeterminantGauge
public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.LayerRowsTranslation
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.MeanTransportsOne
public import CoreLean.WilsonLoop.Core.WindowIdentity

@[expose] public section

/-!
# The currents of the levels of the chain and their invariant subspace

Supplement `S-prop:current-terms`, steps (b)–(c) of its proof, on the tori of the chain.  On the
torus `𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n`, the currents of the step are
the real `1`-forms of the fine lattice of the level with values in `𝔤` (`LevelCurrents`); the
current of a configuration `U` is `J(U)` (`levelCurrent`), and the determinant of the step with an
independent current `c` on the Bloch block `O` is `𝓕_𝒪(U, c)` (`levelCurrentLogDet`).

The window identity reads the levels at the configurations `U(B)` invariant under the translations
`T_p` of `T^{(n+1)}` which fix the plane wave of `q` (`windowConfig`).  Their currents are invariant
too (`eventually_levelCurrent_windowConfig_mem`), and the source's expansion of `𝓕(U, j)` in `j`
is along the currents invariant under `T_p` (`invariantLevelCurrents`): on those the operators of
the step commute with `T_p`, `𝓕_𝒪` is a determinant on the coset `𝒪`, and it is analytic in
`(U, j)`.  The gradient `Θ_𝒪(U)` and the second derivative `𝓕_{jj,𝒪}` are taken along them
(`levelCurrentGradient`, `levelCurrentHessian`).

## Main definitions

* `ZeroCouplingSetting.levelSeq`, `LevelCurrents`: the old sequence of the level, and the real
  currents of its fine lattice.
* `ZeroCouplingSetting.levelCurrent`, `levelCurrentLogDet`: `J(U)` and `𝓕_𝒪(U, c)` at the level.
* `ZeroCouplingSetting.levelFineTranslationHom`: the translations of `T^{(n+1)}` on the fine
  lattice of the level; `invariantLevelCurrents`: the currents invariant under `T_p`.
* `ZeroCouplingSetting.levelCurrentGradient`, `levelCurrentHessian`, `levelCurrentPairing`:
  `Θ_𝒪(U)` and `𝓕_{jj,𝒪}` along the invariant currents, and the source's pairing.

## Main statements

* `ZeroCouplingSetting.levelCurrent_one`, `levelCurrentLogDet_zero`: `J(1) = 0`, `𝓕_𝒪(U, 0) = 0`.
* `ZeroCouplingSetting.levelCurrent_mem_invariantLevelCurrents`: the current of a gauge field
  invariant under the lifts of `T_p` is invariant; `eventually_levelCurrent_windowConfig_mem`:
  the currents of the levels at `U(B)` are, for `B` near `0`.
* `ZeroCouplingSetting.levelCurrentPairing_levelCurrentGradient`: `⟨c, Θ_𝒪(U)⟩ = ∂_c 𝓕_𝒪(U, 0)[c]`.
* `ZeroCouplingSetting.levelCurrentGradient_one`: `Θ_𝒪(1) = 0` for a simple group.
* `ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_chainLandauConfig`: the
  inverses of Core `def:landau-operators`(iv) exist at the levels at `U(B)`; **sorried**.

## References

* Supplement `S-prop:current-terms` (steps (b), (c)), `S-sec:symbols` ("Cosets").
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The currents of the levels -/

/-- **The old sequence of the level `j ≤ n`** on the torus `𝕋_m` of the chain for the step `n + 1`:
the sequence of the data of the form of the level at every configuration (`levelUnitData_S`), whose
fine lattice carries the currents. -/
abbrev levelSeq (n m j : ℕ) (hj : j ≤ n) : SeqDom :=
  RetainedUnit.oldSeq (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
    (Nat.succ_le_succ hj)).toSeqDom j

@[simp]
theorem levelUnitData_S (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).S = P.levelSeq n m j hj :=
  rfl

/-- The scale of the data of the level `j` is `j`. -/
@[simp]
theorem levelUnitData_n (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).n = j :=
  rfl

/-- The old sequence of a level has the length of the chain. -/
@[simp]
theorem levelSeq_k (n m j : ℕ) (hj : j ≤ n) : (P.levelSeq n m j hj).k = (P.chainScales n m).k :=
  rfl

/-- **The scale of the data of a level is at most the length of its sequence**, the hypothesis
`d.n ≤ d.S.k` of the covariance of the data. -/
theorem levelUnitData_n_le (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).n ≤ (P.levelUnitData n m j hj U).S.k := by
  have := P.succ_le_chainScales_k m (Fin.last n)
  simp only [Fin.val_last] at this
  simp only [levelUnitData_n, levelUnitData_S, levelSeq_k]
  omega

/-- The fine lattice of the level is that of the torus. -/
theorem size_eq_N0_levelSeq (n m j : ℕ) (hj : j ≤ n) :
    (P.chainScales n m).size = SequenceAverages.N0 (P.levelSeq n m j hj) :=
  DomainSeq.size_eq_N0_oldSeq _ j

/-- **The lattice `T^{(0)}` of the tower is the fine lattice of the level**: upstream's level `0`
(`levelSize n m 0`), on which the operators of the chain act, and the fine lattice of the old
sequence of the level `j` are both the fine lattice of the torus, with sizes equal only
propositionally. -/
theorem levelSize_zero_eq_N0_levelSeq (n m j : ℕ) (hj : j ≤ n) :
    P.levelSize n m 0 = SequenceAverages.N0 (P.levelSeq n m j hj) :=
  (P.chainScales n m).size_eq_nn.symm.trans (P.size_eq_N0_levelSeq n m j hj)

/-- **The real fine `1`-forms of the level** with values in `𝔤`, the currents of the step. -/
abbrev LevelCurrents (n m j : ℕ) (hj : j ≤ n) : Type :=
  LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (SequenceAverages.N0 (P.levelSeq n m j hj)))

/-- **The current `J(U)` of the level `j`** (Core `def:unit-form`(ii)), as a real current: the
projection onto `𝔤` of the current of the data of the form of the level. -/
def levelCurrent (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    P.LevelCurrents n m j hj :=
  LieSpace.projForm1L2 _ _ (P.levelUnitData n m j hj U).J

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **`𝓕_𝒪(U, c)` at the level `j`** (Supplement `S-prop:current-terms`(b)): the determinant of the
step with the independent real current `c` on the Bloch block `O` (`UnitFormData.currentLogDet` at
the data `levelUnitData`), the translations of `T^{(j+1)}` being indexed by `H` through `φ`. -/
def levelCurrentLogDet (n m j : ℕ) (hj : j ≤ n)
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (U : Config N (P.chainScales n m).size)
    (c : P.LevelCurrents n m j hj) : ℝ :=
  (P.levelUnitData n m j hj U).currentLogDet G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ U) φ ψ₀ O c

/-- **The configuration of the data of the level is the configuration of the torus**, read on the
fine lattice of the old sequence of the level. -/
theorem levelUnitData_U (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).U = U.cast (P.size_eq_N0_levelSeq n m j hj) :=
  rfl

/-- **The sets of the coordinates of a step are invariant under the translations** of
`T^{(j+1)}`: they are all the bonds (`isTranslationInvariant_sets_torusUnitData`). -/
theorem isTranslationInvariant_levelSets (n m j : ℕ) (hj : j ≤ n) :
    (P.levelSets n m j hj).IsTranslationInvariant := by
  have h : (P.levelUnitData n m j hj 1).sets.IsTranslationInvariant :=
    isTranslationInvariant_sets_torusUnitData _ _
  exact h

/-- The configuration of the data of the level at `U = 1` is `1`. -/
theorem levelUnitData_one_U (n m j : ℕ) (hj : j ≤ n) : (P.levelUnitData n m j hj 1).U = 1 :=
  Config.cast_one _

/-- The current of the data of the level at `U = 1` is `J(1) = 0`. -/
theorem levelUnitData_one_J (n m j : ℕ) (hj : j ≤ n) : (P.levelUnitData n m j hj 1).J = 0 := by
  change Form1.cast _ (current _ _ (1 : Config N _)) = 0
  rw [current_one, ← Form1.castₗ_apply, map_zero]

/-- **`J(1) = 0`** at every level. -/
@[simp]
theorem levelCurrent_one (n m j : ℕ) (hj : j ≤ n) : P.levelCurrent n m j hj 1 = 0 := by
  rw [levelCurrent, levelUnitData_one_J]
  exact map_zero _

/-- **`𝓕_𝒪(U, 0) = 0`** at every level (`UnitFormData.currentLogDet_zero`). -/
@[simp]
theorem levelCurrentLogDet_zero (n m j : ℕ) (hj : j ≤ n)
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (U : Config N (P.chainScales n m).size) :
    P.levelCurrentLogDet n m j hj φ ψ₀ O U 0 = 0 :=
  UnitFormData.currentLogDet_zero (d := P.levelUnitData n m j hj U)

/-! ### The currents invariant under `T_p` -/

/-- **The translations of `T^{(n+1)}` on the fine lattice of the level `j`**: `a` moves the fine
lattice by the centre of the cell of `a` (`towerTranslationHom` at the order `0`), read on the
fine lattice of the old sequence of the level. -/
def levelFineTranslationHom (n m j : ℕ) (hj : j ≤ n) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+
      Site (SequenceAverages.N0 (P.levelSeq n m j hj)) :=
  (Site.castAddEquiv (P.levelSize_zero_eq_N0_levelSeq n m j hj)).toAddMonoidHom.comp
    (P.towerTranslationHom n m 0)

/-- `a` moves the fine lattice of the level by the centre of its cell. -/
theorem levelFineTranslationHom_apply (n m j : ℕ) (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.levelFineTranslationHom n m j hj a =
      (((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre a).cast
        (P.size_eq_N0_levelSeq n m j hj) := by
  simp only [levelFineTranslationHom, AddMonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.coe_toAddMonoidHom, Site.castAddEquiv_apply, towerTranslationHom_zero, Site.cast_cast]

/-- **The currents of the level invariant under `T_p`** (Supplement `S-sec:symbols`, "Cosets";
`S-prop:current-terms`(c)): the real currents fixed by the translations of the fine lattice by the
`y ∈ T^{(n+1)}` which fix the plane wave of `q`.  The source expands `𝓕(U, j)` along them. -/
def invariantLevelCurrents (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) : Submodule ℝ (P.LevelCurrents n m j hj) :=
  Representation.invariants
    ((bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace).comp
      (planeWave q).ker.subtype.toMultiplicative)

theorem mem_invariantLevelCurrents {n m j : ℕ} {hj : j ≤ n}
    {q : Site ((P.chainScales n m).cellNum (n + 1))} {c : P.LevelCurrents n m j hj} :
    c ∈ P.invariantLevelCurrents n m j hj q ↔ ∀ y ∈ (planeWave q).ker, ∀ μ x,
      c.ofLp (μ, P.levelFineTranslationHom n m j hj y + x) = c.ofLp (μ, x) := by
  rw [invariantLevelCurrents, Representation.mem_invariants]
  refine ⟨fun h y hy μ x ↦ ?_, fun h g ↦ ?_⟩
  · exact congrFun (congrArg WithLp.ofLp (h (Multiplicative.ofAdd ⟨y, hy⟩))) (μ, x)
  · exact WithLp.ofLp_injective 2 <| funext fun b ↦ h _ (Multiplicative.toAdd g).2 b.1 b.2

/-- **The current of an invariant gauge field is invariant** (Core `eq:current`,
`def:grid-maps`(iii)): if the gauge field `U` with values in `G` is fixed by the lifts of the
translations `y ∈ T_p`, then the current `J(U)` of every level is invariant under `T_p`
(`LatticeSymm.current_act`, `LatticeSymm.formPullback_translation`). -/
theorem levelCurrent_mem_invariantLevelCurrents {n m j : ℕ} (hj : j ≤ n)
    {q : Site ((P.chainScales n m).cellNum (n + 1))} {U : Config N (P.chainScales n m).size}
    (hU : LatticeKappa.IsGField G U)
    (hinv : ∀ y ∈ (planeWave q).ker, AverageHolo.act (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).liftSymm (LatticeSymm.translation y)).bond U = U) :
    P.levelCurrent n m j hj U ∈ P.invariantLevelCurrents n m j hj q := by
  refine P.mem_invariantLevelCurrents.2 fun y hy μ x ↦ ?_
  set c := ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))).centre y
  have hc : AverageHolo.act (LatticeSymm.translation c).bond U = U := hinv y hy
  have hJ : ∀ z, current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace U μ
      (z + c) = current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace U μ z :=
    fun z ↦ by
      have e := LatticeSymm.current_act (LatticeSymm.translation c)
        ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace hU
      rw [hc, LatticeSymm.formPullback_translation] at e
      exact ((congrFun (congrFun e μ) z).trans (by simp [sub_neg_eq_add])).symm
  obtain ⟨x, rfl⟩ : ∃ x' : Site (P.chainScales n m).size,
      x'.cast (P.size_eq_N0_levelSeq n m j hj) = x := ⟨x.cast (P.size_eq_N0_levelSeq n m j hj).symm,
    by simp⟩
  simp only [levelCurrent, levelFineTranslationHom_apply, ← Site.cast_add]
  change LieSpace.proj _ (Form1.cast _ (current _ _ U) μ _) =
    LieSpace.proj _ (Form1.cast _ (current _ _ U) μ _)
  rw [Form1.cast_apply_cast, Form1.cast_apply_cast, add_comm, hJ]

/-- **The currents of the levels at `U(B)` are invariant under `T_p`**, for `B` near `0`, in the
regime, on every torus of the chain which admits the step `n + 1`: `U(B)` is a gauge field with
values in `G` (`eventually_isGField_levelLandauConfig`) fixed by the lifts of the translations
of `T_p`, which fix the average of `B` over `T_p` (`eventually_act_levelLandauConfig_eq_self`,
`fieldEquiv_translation_planeWaveAverage`). -/
theorem eventually_levelCurrent_windowConfig_mem [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ᶠ B in 𝓝 0, P.levelCurrent n m j hj (P.windowConfig n m q B) ∈
            P.invariantLevelCurrents n m j hj q := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self, eventually_isGField_levelLandauConfig]
    with P hinv hU n m hm j hj q
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [ht.eventually (hinv n m hm n le_rfl), ht.eventually (hU n m hm n le_rfl)]
    with B hBinv hBU
  exact P.levelCurrent_mem_invariantLevelCurrents hj hBU fun y hy ↦
    hBinv y (fieldEquiv_translation_planeWaveAverage hy B)

/-! ### `Θ_𝒪` and `𝓕_{jj,𝒪}` along the invariant currents -/

/-- **`Θ_𝒪(U)` at the level `j`** (Supplement `S-prop:current-terms`(c)), along the currents
invariant under `T_p`: the gradient of `c ↦ 𝓕_𝒪(U, c)` on them at `0` for the source's pairing
(`UnitFormData.currentGradient`). -/
def levelCurrentGradient (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) (U : Config N (P.chainScales n m).size) :
    P.invariantLevelCurrents n m j hj q :=
  (P.levelUnitData n m j hj U).currentGradient G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ U) (P.levelTranslationHom n m j) (planeWave q) O
    (P.invariantLevelCurrents n m j hj q)

/-- **`𝓕_{jj,𝒪}` at the level `j`** (Supplement `S-prop:current-terms`(c): `𝓕_{jj} = ∂_j² 𝓕(1, 0)`),
along the currents invariant under `T_p` (`UnitFormData.currentHessian` at `U = 1`). -/
def levelCurrentHessian (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) :
    P.invariantLevelCurrents n m j hj q →L[ℝ] P.invariantLevelCurrents n m j hj q →L[ℝ] ℝ :=
  (P.levelUnitData n m j hj 1).currentHessian G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ 1) (P.levelTranslationHom n m j) (planeWave q) O
    (P.invariantLevelCurrents n m j hj q)

/-- The source's pairing `⟨c, c'⟩ = Σ η⁴ tr c c'` of the real currents of the level, `η = a₀`. -/
def levelCurrentPairing (n m j : ℕ) (hj : j ≤ n) (c c' : P.LevelCurrents n m j hj) : ℝ :=
  (ConcretePairing.pairForm1 (PairConcrete.aC (P.levelSeq n m j hj))
    (LieSpace.valForm1L2 _ _ c) (LieSpace.valForm1L2 _ _ c')).re

/-- The source's pairing of the currents is `η⁴` times their `ℓ²` scalar product, `η = a₀`. -/
theorem levelCurrentPairing_eq (n m j : ℕ) (hj : j ≤ n) (c c' : P.LevelCurrents n m j hj) :
    P.levelCurrentPairing n m j hj c c' =
      SequenceAverages.a0 (P.levelSeq n m j hj) ^ 4 * inner ℝ c c' :=
  LieSpace.re_pairForm1_valForm1L2 _ _ c c'

/-- **`⟨c, Θ_𝒪(U)⟩ = ∂_c 𝓕_𝒪(U, 0)[c]`** for the invariant currents `c`, where `c ↦ 𝓕_𝒪(U, c)` is
differentiable on them at `0` (`UnitFormData.re_pairForm1_currentGradient`). -/
theorem levelCurrentPairing_levelCurrentGradient {n m j : ℕ} {hj : j ≤ n}
    {q : Site ((P.chainScales n m).cellNum (n + 1))}
    {O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))} {U : Config N (P.chainScales n m).size}
    (h : DifferentiableAt ℝ (fun c : P.invariantLevelCurrents n m j hj q ↦
      P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O U c) 0)
    (c : P.invariantLevelCurrents n m j hj q) :
    P.levelCurrentPairing n m j hj c (P.levelCurrentGradient n m j hj q O U) =
      fderiv ℝ (fun c : P.invariantLevelCurrents n m j hj q ↦
        P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O U c) 0 c :=
  UnitFormData.re_pairForm1_currentGradient (d := P.levelUnitData n m j hj U) h c

/-- `𝓕_{jj,𝒪}` is the second derivative of `c ↦ 𝓕_𝒪(1, c)` on the invariant currents at `0`. -/
theorem levelCurrentHessian_eq (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) :
    P.levelCurrentHessian n m j hj q O = fderiv ℝ (fderiv ℝ
      fun c : P.invariantLevelCurrents n m j hj q ↦
        P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O 1 c) 0 :=
  rfl

/-- **`Θ_𝒪(1) = 0`** at every level, for a simple group (Supplement `S-prop:current-terms`(c):
"`Θ(1) = Ad(u)Θ(1)` for every constant `u`, so each `Θ(1)(b)` is an invariant vector of the simple
Lie algebra, hence zero").

The data of the level at `U = 1` have `U = 1` and `J = 0`, fixed by the constant gauge
transformations, and their transports are means (`UnitFormData.hasMeanTransports_of_U_eq_one`,
on every torus of the chain); the constant `Ad_w` preserve the invariant currents.  So
`𝓕_𝒪(1, Ad_w c) = 𝓕_𝒪(1, c)` (step (b), "`𝓕(U^g, Ad(g) j) = 𝓕(U, j)`") and `Θ_𝒪(1)` vanishes
(`UnitFormData.currentGradient_eq_zero`). -/
theorem levelCurrentGradient_one (hsimple : G.IsSimple) (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) :
    P.levelCurrentGradient n m j hj q O 1 = 0 := by
  have hn := P.levelUnitData_n_le n m j hj 1
  have hd : (P.levelUnitData n m j hj 1).HasMeanTransports :=
    UnitFormData.hasMeanTransports_of_U_eq_one P.isLogRadius.pos.le
      (P.levelUnitData_one_U n m j hj) hn
  refine UnitFormData.currentGradient_eq_zero _ hsimple hd hn (fun w ↦ ?_) (fun w ↦ ?_)
    (fun w c hc ↦ ?_)
  · rw [levelUnitData_one_U]
    funext μ x
    simp [Config.gauge]
  · rw [levelUnitData_one_J]
    funext μ x
    simp [AdF1, Ad]
  · refine P.mem_invariantLevelCurrents.2 fun y hy μ x ↦ ?_
    exact congrArg (LieSpace.adHom _ w) (P.mem_invariantLevelCurrents.1 hc y hy μ x)

/-! ### The inverses of the step near `U = 1` -/

/-- **The inverses of Core `def:landau-operators`(iv) exist at the levels at `U(B)`, for `B` near
`0`** (Supplement `S-prop:current-terms`(a): "at a gauge field `G_1` is symmetric and positive
definite", Core `thm:landau-operators`(iv); (c): at `(1, 0)` the form is "`G(1)⁻¹`", positive):
in the regime, on every torus of the chain which admits the step `n + 1`, at every level
`i ≤ n`, the compressed `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` and `Q G_1 Q^*` of the data of the level at
`U(B)` are invertible (`PairConcrete.Data.LandauInvertible`), for `B` near `0`.

At `B = 0` the configuration is `1` and the current `J(1) = 0`, so that `G_1⁻¹` is
`Δ_𝖺(1) = G(1)⁻¹ = 𝐇(1) + DRD^* + Q^*Q`, positive definite on the torus (the constants carry the
mass of `Q^*Q`), and `Q G(1) Q^*` is positive definite since `Q` is onto.  The inner inverses of
upstream's operators exist there as well: the data have `Ω_D` the whole torus and `𝖺 = 1`, and
`G' = (D^*D + Q'^* 𝖺 Q')⁻¹` (`Gp`, `constraintOp0`, with the weights `𝖺_j > 0`) is positive
definite, the constants carrying the mass of `Q'^* 𝖺 Q'`; then `R`, `G_π = G(1)` and its `H`
exist.  All the operators are built from `U(B)` and `J(U(B))`, continuous in `B`, by compositions
and inverses which are units at `B = 0`, so they are continuous at `B = 0` and stay invertible
near it.  Core `thm:landau-operators` is stated on Dirichlet domains; on the torus of the chain the
argument is the one above. -/
theorem eventually_landauInvertible_levelUnitData_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ i : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m i i.is_le
          (P.chainLandauConfig n m B)).pair.LandauInvertible G.lieInput_of_compactSpace := by
  have _ := @eventually_analyticAt_chainLandauConfig
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop
