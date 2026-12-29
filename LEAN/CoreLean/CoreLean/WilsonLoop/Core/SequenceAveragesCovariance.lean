module

public import CoreLean.LocalLevels
public import CoreLean.SFCovarianceLoc1
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.SequenceMeanTransports
public import CoreLean.WilsonLoop.Core.UnitAverageCovariance

/-!
# Gauge covariance of the averages of a sequence: `M^j`, `Q'`, `Q` and `𝖢^{(2)}`

The operators of a pair of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:landau-operators`) read the configuration only through the averaged configurations
`M^j(𝐔)` (`lem:average`), the averages `Q'` of `0`-forms and `Q` of `1`-forms of `def:operators`,
and the part `𝖢^{(2)}` of the second order of the remainder of `def:relative-average-order`.  This
file proves that these are covariant under the gauge transformations, for averages whose domain
and logarithm are invariant, respectively covariant, under the conjugations by the values of the
transformation, at a pair whose transports read by them are means
(`PairConcrete.Data.HasMeanTransports`): the first step of `thm:propagators`(iii) and of the
proof of `thm:unit-lattice`(iv).  The covariance of the operators built on them is
`Core/PairOperatorsCovariance.lean`.

## Main statements

* `CoreLean.MultiscaleAverages.Mpow_gauge_of_conj`, `Mpow_inBall_gauge`: `lem:average`(iii) for
  the iterated averages, `M^j(U^u) = M^j(U)^{u ∘ L^j}`.
* `CoreLean.SFCov.Qpseq_gauge_of_cone`, `SFCov.Qseq_gauge_of_cone`: `Q'(U^u) Ad_u = Ad_{u_𝐁} Q'(U)`
  and `Q(U^u) Ad_u = Ad_{u_c} Q(U)` under the cone conditions of `Core/SequenceMeanTransports.lean`.
* `CoreLean.PairConcrete.analyticAt_Bseq`: `B ↦ B^{(j)}(c)` is analytic at `0` on the cone.
* `CoreLean.PairConcrete.Bseq_gauge_eventually`: near `B = 0`, the dimensionless forms
  `B^{(j)}` of `def:relative-average-order` at `(U^u, Ad_u B)` are `Ad_{u(L^j y)}` of those at
  `(U, B)`, at the bonds with the cone condition.
* `CoreLean.PairConcrete.C2_gauge`:
  `𝖢^{(2)}(U^u; Ad_u A₁, Ad_u A₂)(c) = Ad_{u_c} 𝖢^{(2)}(U; A₁, A₂)(c)`.

## Implementation notes

* **The cones.**  The value of `Q'_j(U) λ`, `Q_j(U) A` or `B^{(j)}` at a point or a bond reads
  the averaged configurations only on its cone, where `MeanTransportsConeSite`,
  `MeanTransportsConeBond` ask the transports to be means; upstream's general inductions
  `SFCov.Qpcomp_gauge_at_of`, `SFCov.Qcomp_gauge_at1_of` take the cone condition as a parameter.
* **`𝖢^{(2)}`** is a second derivative at `0` of `A ↦ B^{(j)}(c)`; its covariance is that of
  `B^{(j)}` near `0` through the continuous linear equivalences `Ad_u` and `Ad_{u_c}`
  (`ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply`).  The covariance of `B^{(j)}`
  holds where the moved configurations `e^{iB^{(l)}} M^l(U)` have mean transports, which is the
  case near `B = 0` (`RelativeAverage.eventually_goodAt`), since `B^{(l)}` is continuous at `0`
  on the cone (`analyticAt_Bseq`) and vanishes there (`RemainderLink.Bseq_zero`).

## References

* Core, `lem:average`(iii), `def:operators`, `def:relative-average-order`, `prop:relative-average`,
  `def:landau-operators`(iii), `thm:propagators`(iii), the proof of `thm:unit-lattice`(iv).
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex SequenceAverages RelativeAverage WilsonLoop

/-! ### The iterated averages -/

namespace MultiscaleAverages

variable {h m k : ℕ} {r : ℝ} {G : GaugeGroup N}

/-- **`lem:average`(iii) for upstream's iterated averages, for any domain and logarithm** which
are invariant, respectively covariant, under the conjugations by a subgroup `H`:
`M^j(U^u) = M^j(U)^{u ∘ L^j}` for `j ≤ k`, `u ∘ L^j` the restriction of `u` to the sites of
`T^{(j)}` (upstream's `SFCov.ups`), for a gauge transformation with values in `H`
(`Mcfg_gauge_of_conj`).  Upstream's `SFCov.Mpow_gauge` is the case `H = ⊤`, `inN = True`,
`log = LogM`. -/
theorem Mpow_gauge_of_conj {H : Subgroup GLN} {inN : GLN → Prop} {log : GLN → Mat}
    (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ H, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W))
    (U : Config N (nn h m k 0)) {u : Site (nn h m k 0) → GLN} (hu : ∀ x, u x ∈ H) :
    ∀ j, j ≤ k → Mpow h m k inN log (U.gauge u) j =
      (Mpow h m k inN log U j).gauge (u ∘ SFCov.ups h m k j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Mpow, Mpow, Mpow_gauge_of_conj hN hlog U hu j (by omega),
      Mcfg_gauge_of_conj hN hlog (u := u ∘ SFCov.ups h m k j) (by omega) _ fun _ ↦ hu _]
    rfl

/-- **`lem:average`(iii) for the iterated averages of the Core** (the ball of radius `r`, the
logarithm `logU`): `M^j(U^u) = M^j(U)^{u ∘ L^j}` for `j ≤ k`, for a gauge transformation with
values in `G`. -/
theorem Mpow_inBall_gauge (U : Config N (nn h m k 0)) {u : Site (nn h m k 0) → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (j : ℕ) (hj : j ≤ k) :
    Mpow h m k (Average.InBall r) Average.logU (U.gauge u) j =
      (Mpow h m k (Average.InBall r) Average.logU U j).gauge (u ∘ SFCov.ups h m k j) :=
  Mpow_gauge_of_conj Average.inBall_conj_of_mem (fun g _ W _ ↦ Average.logU_conj g W) U hu j hj

end MultiscaleAverages

/-! ### `Q'` and `Q` -/

namespace SFCov

open MultiscaleAverages

-- The types are written out: in a `variable` command, `GLN` and `Mat` would not bind `N`.
variable (S : SeqDom) {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  {U : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The covariance of `Q'`** (Core, `thm:propagators`(iii)) for averages whose domain and
logarithm are invariant, respectively covariant, under the conjugations by a subgroup `H`, a gauge
transformation with values in `H` and bounded on `Ad`, and the cone condition of `Q'` at the
points of `𝐁` (`MeanTransportsConeSite`): `Q'(U^u) Ad_u λ = Ad_{u_𝐁} Q'(U) λ`. -/
theorem Qpseq_gauge_of_cone (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ H, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W)) (hu : ∀ x, u x ∈ H)
    (hAd : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hY : ∀ y : BPt S, MeanTransportsConeSite (hS S) S.mT S.k inN log U y.1.1 (crd S y.1.1 y.1.2))
    (lam : Form0 N (SequenceAverages.N0 S)) (y : BPt S) :
    SequenceOperators.Qpseq S inN log (U.gauge u) (fun z ↦ Ad (u z) (lam z)) y =
      Ad (uB S u y) (SequenceOperators.Qpseq S inN log U lam y) := by
  rw [SequenceOperators.Qpseq_apply, SequenceOperators.Qpseq_apply,
    Qpcomp_gauge_at_of _ _ _ U u hAd (fun j hj ↦ Mpow_gauge_of_conj hN hlog U hu j hj.le)
      (MeanTransportsConeSite _ _ _ inN log U) (fun _ _ hg ↦ ⟨hg.1.expsG_le, hg.2⟩) lam y.1.1
      y.2.1 _ (hY y)]
  rfl

/-- **The covariance of `Q`** (Core, `thm:propagators`(iii)) for averages whose domain and
logarithm are invariant, respectively covariant, under the conjugations by a subgroup `H`, a gauge
transformation with values in `H` and bounded on `Ad`, and the cone condition of `Q` at the bonds
of the layers (`MeanTransportsConeBond`): `Q(U^u) Ad_u A = Ad_{u_c} Q(U) A`. -/
theorem Qseq_gauge_of_cone (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ H, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W)) (hu : ∀ x, u x ∈ H)
    (hAd : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ c : LBond S,
      MeanTransportsConeBond (hS S) S.mT S.k inN log U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    Qseq S inN log (U.gauge u) (AdF1 u A) c = Ad (uC S u c) (Qseq S inN log U A c) := by
  rw [Qseq_apply, Qseq_apply,
    Qcomp_gauge_at1_of _ _ _ U u hAd (fun j hj ↦ Mpow_gauge_of_conj hN hlog U hu j hj.le)
      (MeanTransportsConeBond _ _ _ inN log U) (fun _ _ _ ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩)
      A c.1.1 c.2.1 _ _ (hg c)]
  rfl

end SFCov

/-! ### The dimensionless forms `B^{(j)}` and `𝖢^{(2)}` -/

namespace PairConcrete

open MultiscaleAverages

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- The recursion of the dimensionless forms: `B^{(j+1)}(y, κ) = (1/i) log 𝓜_{U^{(j)}}(B^{(j)})`
at the bond `(L y, κ)`. -/
theorem Bseq_succ_apply (U : Config N (nn h m k 0)) (B₀ : Form1 N (nn h m k 0)) (j : ℕ) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Bseq h m k inN log U B₀ (j + 1) κ y =
      relLog (Mpow h m k inN log U j) (Bseq h m k inN log U B₀ j) (up h m k j y) κ h :=
  rfl

/-- The restriction of the dimensionless form `B^{(j)}` to the box of a bond of the level
`j + 1` is continuous at `B = 0` where each of its values on the box is. -/
theorem continuousAt_restrictF_Bseq (U : Config N (nn h m k 0)) {j : ℕ} {y : Site (nn h m k j)}
    {κ : Fin 4} [DecidablePred (InBoxB y h κ)]
    (hc : ∀ ρ z, BoxBond y h κ ρ z →
      ContinuousAt (fun B₀ ↦ Bseq h m k inN log U B₀ j ρ z) 0) :
    ContinuousAt (fun B₀ ↦ restrictF (Bseq h m k inN log U B₀ j) (InBoxB y h κ)) 0 := by
  refine continuousAt_pi.2 fun ρ ↦ continuousAt_pi.2 fun z ↦ ?_
  by_cases hb : BoxBond y h κ ρ z
  · simp only [restrictF_box_apply _ hb]
    exact hc ρ z hb
  · simp only [restrictF_box_apply' _ hb]
    exact continuousAt_const

/-- **`B^{(j)}` is analytic at `B = 0` on the cone**: at a bond with the cone condition
(`MeanTransportsConeBond`), `B ↦ B^{(j)}(c)` is analytic at `0`, each relative average below it
being analytic at `0` (`RelativeAverage.relLog_analyticAt`, upstream's
`LocalLevels.Bseq_comp_analyticAt` on the family of the bonds with the cone condition). -/
theorem analyticAt_Bseq (U : Config N (nn h m k 0)) (j : ℕ) (hj : j ≤ k) (κ : Fin 4)
    (y : Site (nn h m k j)) (hy : MeanTransportsConeBond h m k inN log U j κ y) :
    AnalyticAt ℂ (fun B₀ ↦ Bseq h m k inN log U B₀ j κ y) 0 :=
  LocalLevels.Bseq_comp_analyticAt h m k inN log U
    (fun l ↦ {p | MeanTransportsConeBond h m k inN log U l p.1 p.2}) k le_rfl
    (fun _ _ _ _ hy ρ z h1 h2 ↦ hy.2.2.2.2 ρ z ⟨h1, h2⟩)
    (fun _ _ _ _ hy ↦ relLog_analyticAt hy.1 hy.2.1 hy.2.2.2.1) j hj κ y hy

/-- **`B^{(j)}` is continuous at `B = 0` on the cone** (`analyticAt_Bseq`). -/
theorem continuousAt_Bseq (U : Config N (nn h m k 0)) (j : ℕ) (hj : j ≤ k) (κ : Fin 4)
    (y : Site (nn h m k j)) (hy : MeanTransportsConeBond h m k inN log U j κ y) :
    ContinuousAt (fun B₀ ↦ Bseq h m k inN log U B₀ j κ y) 0 :=
  (analyticAt_Bseq U j hj κ y hy).continuousAt

/-- **The covariance of `B^{(j)}` near `B = 0`** (Core, `prop:relative-average`, the covariance of
the relative averages, iterated along `def:relative-average-order`): if the averaged
configurations are covariant (`hM`) and `u` is bounded on `Ad`, then at a bond `(y, κ)` with the
cone condition, `B^{(j)}(U^u; Ad_u B)(y, κ) = Ad_{u(L^j y)} B^{(j)}(U; B)(y, κ)` for `B` near
`0`. -/
theorem Bseq_gauge_eventually (U : Config N (nn h m k 0)) {u : Site (nn h m k 0) → GLN}
    (hAd : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hM : ∀ j, j < k → Mpow h m k inN log (U.gauge u) j =
      (Mpow h m k inN log U j).gauge (u ∘ SFCov.ups h m k j)) :
    ∀ j, j ≤ k → ∀ κ y, MeanTransportsConeBond h m k inN log U j κ y →
      ∀ᶠ B₀ in 𝓝 0, Bseq h m k inN log (U.gauge u) (AdF1 u B₀) j κ y =
        Ad (u (SFCov.ups h m k j y)) (Bseq h m k inN log U B₀ j κ y)
  | 0, _, _, _, _ => Eventually.of_forall fun _ ↦ rfl
  | j + 1, hj, κ, y, hcone => by
    classical
    obtain ⟨hg, hg', _, _, hrest⟩ := hcone
    have hn := four_mul_add_two_le_nn h m k j (by omega)
    set V := Mpow h m k inN log U j
    set v := u ∘ SFCov.ups h m k j
    set R : Form1 N (nn h m k 0) → Form1 N (nn h m k j) := fun B₀ ↦
      restrictF (Bseq h m k inN log U B₀ j) (InBoxB (up h m k j y) h κ)
    -- `R` tends to `0` at `0`
    have hR : Tendsto R (𝓝 0) (𝓝 0) := by
      have hr := continuousAt_restrictF_Bseq (y := up h m k j y) (κ := κ) U fun ρ z hb ↦
        continuousAt_Bseq U j (by omega) ρ z (hrest ρ z hb)
      have h0 : R 0 = 0 := by
        funext ρ z
        simp [R, restrictF, RemainderLink.Bseq_zero]
      rw [← h0]
      exact hr
    -- the covariance on the box, by induction
    have hbox : ∀ᶠ B₀ in 𝓝 0, ∀ ρ z, BoxBond (up h m k j y) h κ ρ z →
        Bseq h m k inN log (U.gauge u) (AdF1 u B₀) j ρ z =
          Ad (v z) (Bseq h m k inN log U B₀ j ρ z) := by
      refine eventually_all.2 fun ρ ↦ eventually_all.2 fun z ↦ ?_
      by_cases hb : BoxBond (up h m k j y) h κ ρ z
      · filter_upwards [Bseq_gauge_eventually U hAd hM j (by omega) ρ z (hrest ρ z hb)]
          with B₀ hB₀ _ using hB₀
      · exact Eventually.of_forall fun _ hb' ↦ absurd hb' hb
    filter_upwards [hbox, hR.eventually (eventually_goodAt hg),
      hR.eventually (eventually_goodAt hg')] with B₀ h1 h2 h3
    rw [Bseq_succ_apply, Bseq_succ_apply, hM j (by omega),
      relLog_box' _ hn (B' := RelativeAverage.AdF v (R B₀)) fun ρ z hb ↦ by
        rw [h1 ρ z hb]
        simp only [RelativeAverage.AdF, R, restrictF_box_apply _ hb],
      relLog_box' (B := Bseq h m k inN log U B₀ j) (B' := R B₀) _ hn fun ρ z hb ↦
        (restrictF_box_apply _ hb).symm]
    exact relLog_of_relAvg _ (relAvg_gauge V v (R B₀) (up h m k j y) κ h (hAd _) (hAd _)
      hg.expsG_le h2.expsG_le hg'.expsG_le h3.expsG_le)

variable (S : SeqDom) {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The covariance of `A ↦ B^{(j)}(c)` near `A = 0`**, `B^{(0)} = a₀ A`, at a bond `c` of the
layers with the cone condition, for averages whose domain and logarithm are invariant,
respectively covariant, under the conjugations by a subgroup `H` and a gauge transformation with
values in `H` and bounded on `Ad`. -/
theorem remMap_gauge_eventually (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ H, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W)) (hu : ∀ x, u x ∈ H)
    (hAd : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) {c : LBond S}
    (hc : MeanTransportsConeBond (hS S) S.mT S.k inN log U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    ∀ᶠ A in 𝓝 0, remMap S inN log (U.gauge u) c (AdF1 u A) =
      Ad (SFCov.uC S u c) (remMap S inN log U c A) := by
  have ht : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const_smul (aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S)))
  filter_upwards [ht.eventually (Bseq_gauge_eventually U hAd
    (fun j hj ↦ Mpow_gauge_of_conj hN hlog U hu j hj.le) c.1.1 c.2.1 _ _ hc)] with A hA
  have hs : AdF1 u (aC S • A) = aC S • AdF1 u A := by
    funext μ x
    exact Ad_smul _ _ _
  simp only [remMap, ← hs]
  exact hA

/-- **`thm:propagators`(iii) for `𝖢^{(2)}`** (Core, `def:landau-operators`(iii), the proof of
`thm:unit-lattice`(iv)): for averages whose domain and logarithm are invariant, respectively
covariant, under the conjugations by a subgroup `H`, a gauge transformation with values in `H` and
bounded on `Ad`, and a bond `c` of the layers with the cone condition,
`𝖢^{(2)}(U^u; Ad_u A₁, Ad_u A₂)(c) = Ad_{u_c} 𝖢^{(2)}(U; A₁, A₂)(c)`: the second derivative at `0`
of the covariance of `B^{(j)}` near `0` (`remMap_gauge_eventually`). -/
theorem C2_gauge (hN : ∀ g ∈ H, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ H, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W)) (hu : ∀ x, u x ∈ H)
    (hAd : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖) {c : LBond S}
    (hc : MeanTransportsConeBond (hS S) S.mT S.k inN log U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) :
    C2 S inN log (U.gauge u) (AdF1 u A₁) (AdF1 u A₂) c =
      Ad (SFCov.uC S u c) (C2 S inN log U A₁ A₂ c) := by
  have hf : remMap S inN log (U.gauge u) c =ᶠ[𝓝 0]
      AdCLE (SFCov.uC S u c) ∘ remMap S inN log U c ∘ (AdFCLE u).symm := by
    have ht : Tendsto (AdFCLE u).symm (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (AdFCLE u).symm.continuous.tendsto 0
    filter_upwards [ht.eventually (remMap_gauge_eventually S hN hlog hu hAd hc)] with A hA
    simp only [Function.comp_apply, AdFCLE_symm_apply] at hA ⊢
    rw [← AdF_eq_AdF1, AdF_inv] at hA
    exact hA
  simp only [C2, LinearMap.mk₂_apply]
  rw [hf.fderiv.fderiv_eq, ContinuousLinearEquiv.fderiv_fderiv_comp_comp_symm_apply]
  simp only [AdFCLE_symm_apply, map_zero, AdF_eq_AdF1]
  rw [show AdF1 (fun z ↦ (u z)⁻¹) (AdF1 u A₁) = A₁ from AdF_inv' u A₁,
    show AdF1 (fun z ↦ (u z)⁻¹) (AdF1 u A₂) = A₂ from AdF_inv' u A₂, Ad_smul]
  rfl

end PairConcrete

end CoreLean
