import CoreLean.WilsonLoop.Core.LayerBondTransport
import CoreLean.WilsonLoop.Core.MultiscaleBridge
import CoreLean.WilsonLoop.Core.PairOperatorsTransport

/-!
# The isometries of a sequence transport the inputs of the operators of a pair

Let `r : x ↦ P x + t` be an isometry of a sequence in upstream's sense (`SignedPerm.IsoData`), and
`d`, `d'` two pairs (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:landau-operators`) with
`d'` at the transported configuration and current: `U' = r U`, `J' = r_* J` (`def:grid-maps`(iii)),
for a configuration `U` with values in `G`.  The transports of the four spaces of the operators
(upstream's `iso0`, `isoForm`, `isoB`, and the transport `lbTransport` of the functions on the
bonds of the layers at given configurations of the scales) preserve the pairings and intertwine the
compressions, `D`, the gauge defects, the compressed Hessian and the constraint weights at `d` and
`d'` (upstream's `SignedPerm.*_config`).  So once the averages are intertwined
(`PairConcrete.Data.AveragesTransport`) the inputs of the operators are
(`SignedPerm.dataTransport`), and every operator of `def:landau-operators` is
(`PairConcrete.Data.Transport.H1_eq`, `blockOperator_eq`).

## Main definitions

* `CoreLean.RetainedSmallField.SignedPerm.iso0LE`, `isoBLE`: upstream's transports of the
  `0`-forms and of the functions on `𝐁` as linear equivalences.

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.piF1_isoForm_of_mem_lieCStabilizer`,
  `piFun_lbTransport`, `mulW_lbTransport`: the compressions and the weights of the scales commute
  with the transports, for configurations with values in the stabiliser of `𝔤^c`.
* `CoreLean.RetainedSmallField.SignedPerm.piF1_hessLin_isoForm_of_mem_lieCStabilizer` (owed): the
  compressed Hessian is transported at a configuration with values in the stabiliser of `𝔤^c`,
  hence at one with values in `G`.
* `CoreLean.MultiscaleAverages.isGField_Mpow_inBall`: the averages of the Core of a configuration
  with values in `G` have their values in `G`.
* `CoreLean.RetainedSmallField.SignedPerm.dataTransport`: the inputs of the operators of the pairs
  are intertwined once the averages are.

## Implementation notes

* **`G` and `G^c`.**  Upstream's `SignedPerm.piF1_isoForm` and `SignedPerm.hessOp_compress_config`
  ask the configuration in `G^c`; a configuration with values in `G` is in `G^c` only for a
  connected `G` (`GaugeGroup.carrier_le_complexified`).  The compressions only need the values in
  the stabiliser `G.lieCStabilizer` of `𝔤^c`, which contains `G`
  (`piF1_isoForm_of_mem_lieCStabilizer`).  The transport of the compressed Hessian at a
  configuration with values in the stabiliser, which contains a possibly disconnected `G`, is
  stated (`piF1_hessLin_isoForm_of_mem_lieCStabilizer`) and owed: upstream's proof asks `U` in
  `G^c` for the expansion of the action along `e^{isaA} U` (`action_expansion_hessOp`, through
  `hessQuad_config`).

## References

* Core, `def:grid-maps`(iii), `lem:permuted-grid-maps`, `def:landau-operators`, the proof of
  `thm:unit-lattice`(iv)(b).
-/

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators MultiscaleAverages ConcretePairing
  PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The averages of the Core of a configuration with values in `G` have their values in `G`**
(Core, `lem:average`(i)): the iterated average `M^j` with the ball of radius `r` and the logarithm
`logU`, `j ≤ k`, is the average of a gauge field (`WilsonLoop.toConfig_averagePow`). -/
theorem MultiscaleAverages.isGField_Mpow_inBall {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {h m k j : ℕ} (hj : j ≤ k) {U : Config N (nn h m k 0)}
    (hU : LatticeKappa.IsGField G U) :
    LatticeKappa.IsGField G (Mpow h m k (Average.InBall r) Average.logU U j) := by
  have e := WilsonLoop.toConfig_averagePow hr hj
    ((WilsonLoop.GField.ofConfig U hU).cast (WilsonLoop.fineSize_nn hj).symm)
  rw [WilsonLoop.GField.cast_cast, WilsonLoop.GField.cast_rfl,
    WilsonLoop.GField.toConfig_ofConfig] at e
  rw [← e]
  exact WilsonLoop.GField.isGField_toConfig _

namespace RetainedSmallField.SignedPerm

variable (P : SignedPerm)

/-! ### The transports as linear equivalences -/

/-- **Upstream's transport of the `0`-forms** `λ ↦ λ ∘ r⁻¹` (`iso0`) as a linear equivalence. -/
def iso0LE {n : ℕ} [NeZero n] (t : Site n) : Form0 N n ≃ₗ[ℂ] Form0 N n :=
  LinearEquiv.ofLinearMap (P.iso0L t) (P.iso0Li t) (P.iso0L_mul_inv t) (P.iso0Li_mul t)

@[simp]
theorem iso0LE_apply {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) :
    P.iso0LE t l = P.iso0 t l :=
  rfl

variable (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)

/-- **Upstream's transport of the functions on `𝐁`** `μ ↦ μ ∘ r⁻¹` (`isoB`) as a linear
equivalence. -/
def isoBLE : (BPt S → Mat) ≃ₗ[ℂ] (BPt S → Mat) :=
  LinearEquiv.funCongrLeft ℂ Mat (P.bpEquiv S hd).symm

@[simp]
theorem isoBLE_apply (μ : BPt S → Mat) : P.isoBLE S hd μ = P.isoB S hd μ :=
  rfl

/-! ### The compressions and the weights -/

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- The compression of the functions on `𝐁` commutes with their transport. -/
theorem piFun_isoB (μ : BPt S → Mat) :
    piFun hG (BPt S) (P.isoB S hd μ) = P.isoB S hd (piFun hG (BPt S) μ) :=
  rfl

/-- **The compression of the functions on the bonds of the layers commutes with their
transport** at configurations of the scales with values in the stabiliser of `𝔤^c` at the bonds of
the layers. -/
theorem piFun_lbTransport (V : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (hV : ∀ c : LBond S, V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ∈ G.lieCStabilizer)
    (ν : LBond S → Mat) :
    piFun hG (LBond S) (P.lbTransport S hd V ν) = P.lbTransport S hd V (piFun hG (LBond S) ν) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  simp only [piFun, LinearMap.coe_mk, AddHom.coe_mk, lbTransport_apply_lbEquiv, lbWeight_apply]
  split_ifs
  · rw [proj_neg' hG, proj_Ad_of_mem_lieCStabilizer hG (inv_mem (hV c))]
  · rfl

omit [NeZero N] in
/-- **A weight of the scales commutes with the transport of the functions on the bonds of the
layers** (upstream's `isoLB_mulW` for `lbTransport`). -/
theorem mulW_lbTransport (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) (w : LBond S → ℂ)
    (hw : ∀ c, w (P.lbEquiv S hd c) = w c) (ν : LBond S → Mat) :
    mulW w (P.lbTransport S hd V ν) = P.lbTransport S hd V (mulW w ν) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, lbTransport_apply_lbEquiv, hw, map_smul]

/-- **The compression of the `1`-forms commutes with the transport** when `Ω_D` is preserved and
the values of `W` lie in the stabiliser of `𝔤^c`.  Upstream's `piF1_isoForm` is the case of the
values in `G^c` (`GaugeGroup.complexified_le_lieCStabilizer`). -/
theorem piF1_isoForm_of_mem_lieCStabilizer {n : ℕ} [NeZero n] (t : Site n) (W : Config N n)
    (hW : ∀ μ x, W μ x ∈ G.lieCStabilizer) (D : Set (Site n))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (A : Form1 N n) :
    piF1 hG D (RetainedUnit.isoForm P t W A) = RetainedUnit.isoForm P t W (piF1 hG D A) := by
  funext ν y
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (ν, y)
  obtain ⟨rfl, rfl⟩ : ν = (P.bondImg t b).1 ∧ y = (P.bondImg t b).2 := by
    rw [show P.bondImg t b = P.bondEquiv t b from rfl, hb]
    exact ⟨rfl, rfl⟩
  rw [P.isoForm_at_bondImg]
  simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hbD : b.2 ∈ bondsOf D b.1
  · rw [Set.indicator_of_mem ((P.bondsOf_iso t D hD b).2 hbD), Set.indicator_of_mem hbD,
      P.isoForm_at_bondImg]
    split_ifs
    · rw [proj_neg' hG, proj_Ad_of_mem_lieCStabilizer hG (inv_mem (hW _ _))]
    · rfl
  · rw [Set.indicator_of_notMem (fun h ↦ hbD ((P.bondsOf_iso t D hD b).1 h)),
      Set.indicator_of_notMem hbD]
    split_ifs
    · simp [Ad]
    · rfl

/-- **The compressed Hessian is transported** at a configuration with values in the stabiliser
of `𝔤^c` (Core, `def:hessian`, `def:grid-maps`(iii)): `π_D Δ(rU) π_D r_* = r_* π_D Δ(U) π_D` when
`Ω_D` is preserved.  The stabiliser contains `G` (`GaugeGroup.carrier_le_lieCStabilizer`) and
`G^c`.

Owed.  Upstream's `SignedPerm.hessOp_compress_config` is the case of a configuration with values
in `G^c`, which contains `G` for a connected `G` only (`GaugeGroup.carrier_le_complexified`).  Its
proof uses the values in `G^c` in two places: the transport of the forms with values in `𝔤^c`
(`isoForm_lieC`, `isoForm_preimage_lieC`, `piF1_isoForm`), which needs only the stabiliser of
`𝔤^c` (compare `piF1_isoForm_of_mem_lieCStabilizer`), and the expansion of the action along
`e^{isaA} U` (`action_expansion_hessOp`, through `hessQuad_config`), whose hypothesis `U ∈ G^c`
is the one to generalise. -/
theorem piF1_hessLin_isoForm_of_mem_lieCStabilizer {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (t : Site n) (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (D : Set (Site n))
    (hD : ∀ x, x ∈ D ↔ P.apply x + t ∈ D) (A : Form1 N n) :
    piF1 hG D (hessLin a hG ha (P.config t U) (RetainedUnit.isoForm P t U (piF1 hG D A))) =
      RetainedUnit.isoForm P t U (piF1 hG D (hessLin a hG ha U (piF1 hG D A))) := by
  sorry

/-! ### The inputs of the operators of the pairs -/

/-- **An isometry of the sequence intertwines the inputs of the operators of two pairs** (Core,
`def:grid-maps`(iii), `lem:permuted-grid-maps`, `def:landau-operators`, the proof of
`thm:unit-lattice`(iv)(b)): let `r : x ↦ P x + t` be an isometry of `S`, and `d`, `d'` pairs
with the configuration `U' = r U`, `U` with values in `G`, the current `J' = r_* J`, the same
constant `𝖺` and the same domain `Ω_D`, preserved by `r`.  The transports of the `0`-forms, of the
`1`-forms at `U`, of the functions on `𝐁` and of the functions on the bonds of the layers at
configurations `V_j` of the scales with values in the stabiliser of `𝔤^c` intertwine the inputs
of the operators at `d` and `d'` as soon as they intertwine the averages. -/
theorem dataTransport {d d' : Data S N} (hU : LatticeKappa.IsGField G d.U)
    (hU' : d'.U = P.config t d.U) (hJ : d'.J = RetainedUnit.isoForm P t d.U d.J)
    (haa : d'.aa = d.aa) (hΩ : d'.ΩD = d.ΩD) (hD : ∀ x, x ∈ d.ΩD ↔ P.apply x + t ∈ d.ΩD)
    (V : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (hV : ∀ c : LBond S, V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ∈ G.lieCStabilizer)
    (hav : d.AveragesTransport d' (P.iso0LE t) (P.isoFormCLE t d.U).toLinearEquiv
      (P.isoBLE S hd) (P.lbTransport S hd V)) :
    d.Transport hG d' (P.iso0LE t) (P.isoFormCLE t d.U).toLinearEquiv (P.isoBLE S hd)
      (P.lbTransport S hd V) where
  toAveragesTransport := hav
  pairForm0_map := P.pairForm0_iso0 t (aC S)
  pairForm1_map := P.pairForm1_isoForm t d.U (aC S)
  pairB_map := P.pairB_isoB S hd
  pairLB_map := P.pairLB_lbTransport hd V
  piF0_map l := by
    rw [hΩ]
    exact P.piF0_iso0 hG t d.ΩD hD l
  piF1_map A := by
    rw [hΩ]
    exact P.piF1_isoForm_of_mem_lieCStabilizer hG t d.U
      (fun μ x ↦ GaugeGroup.carrier_le_lieCStabilizer (hU μ x)) d.ΩD hD A
  piB_map := P.piFun_isoB S hd hG
  piL_map := P.piFun_lbTransport S hd hG V hV
  D0L_map l := by
    rw [hU']
    exact P.D0_config (aC S) t d.U l
  defect1_map l B := by
    rw [hU']
    exact P.defect1_config t d.U l B
  defect3_map l l' := by
    rw [hU']
    exact P.defect3s_config (aC S) (aC_ne S) t d.U l l'
  hess_map A := by
    rw [hU', hΩ]
    exact P.piF1_hessLin_isoForm_of_mem_lieCStabilizer hG (aC_ne S) t d.U
      (fun μ x ↦ GaugeGroup.carrier_le_lieCStabilizer (hU μ x)) d.ΩD hD A
  J_eq := hJ
  weightB_map μ := by
    rw [haa]
    exact P.isoB_mulW S hd _ (fun _ ↦ rfl) μ
  constraintMul_map ν := by
    rw [constraintMul, constraintMul, haa]
    exact P.mulW_lbTransport S hd V _ (fun _ ↦ rfl) ν

end RetainedSmallField.SignedPerm

end CoreLean
