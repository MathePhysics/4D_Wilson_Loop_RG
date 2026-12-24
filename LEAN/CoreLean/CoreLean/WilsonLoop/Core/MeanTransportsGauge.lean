module

public import CoreLean.WilsonLoop.Core.GaussianNormalisation
public import CoreLean.WilsonLoop.Core.PairOperatorsCovariance

@[expose] public section

/-!
# The mean transports are gauge invariant

The transports read by the operators of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`) are means (`def:group-mean`,
`lem:group-mean`) at a pair iff they are at its gauge transform by a gauge transformation with
values in `G`: the averages `M^j` are covariant (`lem:average`(iii),
`MultiscaleAverages.Mpow_gauge_of_conj`), and the conditions which make the transports means are
read on the quotients of holonomies with a common end, on the relative exponents and on the
loops of the averages, which a unitary gauge transformation conjugates (upstream's
`RelativeAverage.goodAt_gauge`, `loopsGood_gauge`, `hol_lpath_gauge`, `expsG_gauge`).

## Main statements

* `CoreLean.WilsonLoop.loopsIn_gauge_iff`: the loops of a bond lie in a conjugation-invariant set
  at `V^u` iff they do at `V`.
* `CoreLean.WilsonLoop.meanTransportsConeBond_gauge_iff`, `meanTransportsConeSite_gauge_iff`: the
  cone conditions of `Q_j` and `Q'_j`.
* `CoreLean.PairConcrete.Data.hasMeanTransports_gauge_iff`: the transports read by the operators of
  a pair are means at the transformed pair iff they are at the pair.
* `CoreLean.WilsonLoop.UnitFormData.hasMeanTransports_gauge_iff`: the same for the data of the form
  of the unit lattice, with the transports of `V^{(n)}` at the sites of `𝐆^{(2)}`.
* `CoreLean.WilsonLoop.hasMeanTransports_torusUnitData_gauge_iff`: the same for the data of a step
  on the torus at `U^u` and at `U`.

## Implementation notes

The conditions are stated for averages whose domain `inN` and logarithm `log` are invariant,
respectively covariant, under the conjugations by a subgroup `H` of unitary matrices, the setting
of `Mpow_gauge_of_conj`; the Core's averages (`Average.InBall r`, `Average.logU`) with `H = G`
are the case used.  The one-sided statements were not needed before: the gauge covariance of the
form (`unitForm_gauge`) asks the condition at the pair only.

## References

* Core `def:average`, `lem:average`(iii), `def:group-mean`, `lem:group-mean`, `def:unit-form`,
  `thm:unit-lattice`(iv).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open MultiscaleAverages RelativeAverage BlockPaths LatticePaths

/-! ### The loops and the cone conditions -/

section Cone

variable {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The loops of a bond lie in a conjugation-invariant set at `V^u` iff they do at `V`**: the
holonomy of a loop `ℓ_c(x, Γ, Γ')`, which begins and ends at `c₋`, is conjugated by `u(c₋)`
(`RelativeAverage.hol_lpath_gauge`). -/
theorem loopsIn_gauge_iff {n : ℕ} [NeZero n] (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    {V : Config N n} {u : Site n → GLN} (hu : ∀ x, u x ∈ H) {y : Site n} {μ : Fin 4} {h : ℕ} :
    LoopsIn inN (V.gauge u) y μ h ↔ LoopsIn inN V y μ h := by
  simp only [LoopsIn, hol_lpath_gauge, hN _ (hu y)]

variable (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
  (hlog : ∀ g ∈ H, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W))
  (hH : ∀ g ∈ H, (g : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {h m k : ℕ} {U : Config N (nn h m k 0)} {u : Site (nn h m k 0) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  (hu : ∀ x, u x ∈ H)

include hN hlog hH hu in
/-- **The cone condition of `Q_j` is gauge invariant** (Core `lem:average`(iii),
`lem:group-mean`): for a gauge transformation with values in a subgroup `H` of unitary matrices
under whose conjugations the domain and the logarithm of the averages are invariant, respectively
covariant, the cone condition at a bond of `T^{(j)}`, `j ≤ k`, holds at `U^u` iff it holds at `U`:
`M^l(U^u) = M^l(U)^{u ∘ L^l}` (`Mpow_gauge_of_conj`), and `GoodAt`, `LoopsIn` and `LoopsGood` are
invariant under unitary gauge transformations. -/
theorem meanTransportsConeBond_gauge_iff :
    ∀ j ≤ k, ∀ κ y, MeanTransportsConeBond h m k inN log (U.gauge u) j κ y ↔
      MeanTransportsConeBond h m k inN log U j κ y
  | 0, _, _, _ => Iff.rfl
  | j + 1, hj, κ, y => by
    have hu' : ∀ x, (((u ∘ SFCov.ups h m k j) x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x ↦ hH _ (hu _)
    simp only [MeanTransportsConeBond, Mpow_gauge_of_conj hN hlog U hu j (by omega),
      goodAt_gauge hu', loopsIn_gauge_iff hN (u := u ∘ SFCov.ups h m k j) fun x ↦ hu _,
      loopsGood_gauge hu', meanTransportsConeBond_gauge_iff j (by omega)]

include hN hlog hH hu in
/-- **The cone condition of `Q'_j` is gauge invariant** (Core `lem:average`(iii),
`lem:group-mean`): under the hypotheses of `meanTransportsConeBond_gauge_iff`,
`M^l(U^u) = M^l(U)^{u ∘ L^l}` (`Mpow_gauge_of_conj`), and `GoodAt` is invariant under unitary
gauge transformations. -/
theorem meanTransportsConeSite_gauge_iff :
    ∀ j ≤ k, ∀ y, MeanTransportsConeSite h m k inN log (U.gauge u) j y ↔
      MeanTransportsConeSite h m k inN log U j y
  | 0, _, _ => Iff.rfl
  | j + 1, hj, y => by
    have hu' : ∀ x, (((u ∘ SFCov.ups h m k j) x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x ↦ hH _ (hu _)
    simp only [MeanTransportsConeSite, Mpow_gauge_of_conj hN hlog U hu j (by omega),
      goodAt_gauge hu', meanTransportsConeSite_gauge_iff j (by omega)]

end Cone

end WilsonLoop

/-! ### The pairs -/

namespace PairConcrete

open Lattices SequenceIndex SequenceAverages WilsonLoop

variable {S : SeqDom} {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The transports read by the operators of a pair are means at the transformed pair iff they
are at the pair** (Core `lem:average`(iii), `lem:group-mean`, `thm:propagators`(iii)), for a gauge
transformation with values in a subgroup `H` of unitary matrices under whose conjugations the
domain and the logarithm of the averages of the pair are invariant, respectively covariant
(`meanTransportsConeBond_gauge_iff`, `meanTransportsConeSite_gauge_iff`). -/
theorem Data.hasMeanTransports_gauge_iff (d : Data S N)
    (hN : ∀ g ∈ H, ∀ W, d.inN (g * W * g⁻¹) ↔ d.inN W)
    (hlog : ∀ g ∈ H, ∀ W, d.inN W → d.log (g * W * g⁻¹) = Ad g (d.log W))
    (hH : ∀ g ∈ H, ((g : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ H) :
    (d.gauge u).HasMeanTransports ↔ d.HasMeanTransports := by
  have hb : ∀ c : LBond S, MeanTransportsConeBond (hS S) S.mT S.k d.inN d.log (d.U.gauge u)
      c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ↔
      MeanTransportsConeBond (hS S) S.mT S.k d.inN d.log d.U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) :=
    fun c ↦ meanTransportsConeBond_gauge_iff hN hlog hH hu _ c.2.1 _ _
  have hs : ∀ y : BPt S, MeanTransportsConeSite (hS S) S.mT S.k d.inN d.log (d.U.gauge u)
      y.1.1 (crd S y.1.1 y.1.2) ↔
      MeanTransportsConeSite (hS S) S.mT S.k d.inN d.log d.U y.1.1 (crd S y.1.1 y.1.2) :=
    fun y ↦ meanTransportsConeSite_gauge_iff hN hlog hH hu _ y.2.1 _
  exact ⟨fun hd ↦ ⟨fun c ↦ (hb c).1 (hd.layerBond c), fun y ↦ (hs y).1 (hd.layerPoint y)⟩,
    fun hd ↦ ⟨fun c ↦ (hb c).2 (hd.layerBond c), fun y ↦ (hs y).2 (hd.layerPoint y)⟩⟩

end PairConcrete

/-! ### The data of the form of the unit lattice -/

namespace WilsonLoop

namespace UnitFormData

variable {L m : ℕ} [NeZero (L * m)] {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The transports read by the form are means at the transformed pair iff they are at the
pair** (Core `def:unit-form`, `lem:average`(iii), `lem:group-mean`, the proof of
`thm:unit-lattice`(iv)), for a gauge transformation `u` of `T^{(0)}` with values in `G`: those of
the pair (`PairConcrete.Data.hasMeanTransports_gauge_iff`), and those of
`V^{(n)}(U^u) = V^{(n)}(U)^v` at the sites of `𝐆^{(2)}`, `v` the values of `u` at the sites of
`T^{(n)}` (`UnitFormData.config_gauge`, `Config.hasBlockMeanTransports_gauge_iff`). -/
theorem hasMeanTransports_gauge_iff {G : GaugeGroup N} (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) : (d.gauge u).HasMeanTransports ↔ d.HasMeanTransports := by
  have hp : (d.gauge u).pair.HasMeanTransports ↔ d.pair.HasMeanTransports :=
    d.pair.hasMeanTransports_gauge_iff (H := G.carrier)
      (fun g hg W ↦ Average.inBall_conj_of_mem g hg W) (fun g _ W _ ↦ Average.logU_conj g W)
      G.unitary hu
  have hc : (d.gauge u).config.HasBlockMeanTransports L (d.gauge u).gaugeSites ↔
      d.config.HasBlockMeanTransports L d.gaugeSites := by
    rw [config_gauge hu hn]
    exact Config.hasBlockMeanTransports_gauge_iff _ _ (fun z ↦ G.unitary _ (siteGauge_mem hu z)) _
  exact ⟨fun hd ↦ ⟨hp.1 hd.pair, hc.1 hd.gaugeSites⟩, fun hd ↦ ⟨hp.2 hd.pair, hc.2 hd.gaugeSites⟩⟩

end UnitFormData

/-! ### The torus -/

variable {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The transports read by the form of a step on the torus are means at `U^u` iff they are at
`U`** (Core `def:unit-form`, `lem:average`(iii), `lem:group-mean`, `eq:current-covariance`), for
every gauge transformation `u` of `T^{(0)}` with values in `G`: the data at `U^u` are the
transformed data (`DomainSeq.stepData_gauge`, `current_gauge_of_mem_carrier`), and
`UnitFormData.hasMeanTransports_gauge_iff`. -/
theorem hasMeanTransports_torusUnitData_gauge_iff {U : Config N S.size}
    {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) :
    (torusUnitData hG S e he R r n hn (U.gauge u)).HasMeanTransports ↔
      (torusUnitData hG S e he R r n hn U).HasMeanTransports := by
  have hk : (torusUnitData hG S e he R r n hn U).n ≤ (torusUnitData hG S e he R r n hn U).S.k := by
    change n ≤ S.k
    omega
  rw [torusUnitData, torusUnitData, current_gauge_of_mem_carrier _ hG U hu,
    DomainSeq.stepData_gauge]
  exact UnitFormData.hasMeanTransports_gauge_iff (fun _ ↦ hu _) hk

end WilsonLoop

end CoreLean
