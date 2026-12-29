module

public import CoreLean.WilsonLoop.Core.PairOperatorsCovariance
public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.Core.UnitMapsCovariance
public import CoreLean.WilsonLoop.Core.UnitFormWith

/-!
# Gauge covariance of the form of the unit lattice, `Γ_T` and `C^{(n)}`: `thm:unit-lattice`(iv)

The proof of `thm:unit-lattice`(iv) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads:
the operators `G'`, `R`, `G`, `Δ'_π`, `Δ^{(2)}`, `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` at the
transformed pair are the conjugates of those at the pair (`thm:propagators`(iii) and the
definitions), and so is the current; the average `V^{(n)}` is transformed by the values of `u` at
the points of `T^{(n)}` (`lem:average`(iii)); `Q̃`, `C̃`, `h` and `C` are covariant and `𝐆^{(2)}` is
invariant (`lem:unit-maps`(iv), the remark after `def:unit-form`); "so the kernels are conjugated
as stated".  This file assembles that argument for the form of the unit lattice of any data
(`UnitFormData`), at the pairs at which the transports read by the form are means
(`UnitFormData.HasMeanTransports`), and derives the covariance of the operator `Γ_T` and of the
covariance `C^{(n)}` on the functions on every set of bonds.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.gauge d u`: the data at the transformed pair.
* `CoreLean.WilsonLoop.UnitFormData.siteGauge d u`: the values of `u` at the sites of `T^{(n)}`,
  a gauge transformation of the unit lattice.

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.config_gauge`, `UnitFormData.embed_siteGauge`: the average and
  the functions on the layers are covariant.
* `CoreLean.WilsonLoop.UnitFormData.transport_gauge`: the adjoint actions of `u` form a
  `Data.Transport` from the pair to the transformed pair.
* `CoreLean.WilsonLoop.unitFormWith_gauge`: the form for given operators and a current
  (`unitFormWith`) at the transformed data, the conjugated operators, `Ad_u j` and
  `(Ad_v B, Ad_v B')` is the form at the data, the operators, `j` and `(B, B')`.
* `CoreLean.WilsonLoop.unitForm_gauge`: `Δ^{(n)}` at `(U^u, Ad_u J)` and `(Ad_v B, Ad_v B')` is
  `Δ^{(n)}` at `(U, J)` and `(B, B')`, `v` the values of `u` at the sites of `T^{(n)}`.
* `CoreLean.WilsonLoop.unitGamma_gauge`, `unitCovariance_gauge`: `Γ'_T Ad_v = Ad_v Γ_T` and
  `C'^{(n)} Ad_v = Ad_v C^{(n)}` on the functions on every set `T` of bonds.

## Implementation notes

* **The hypotheses.**  The gauge transformation takes its values in `G`, as in the Core; the data
  satisfy `UnitFormData.HasMeanTransports` at the pair, and nothing is asked at the transformed
  pair: the covariance is proved from the pair.  (The condition is expected to be gauge invariant,
  the transports being conjugated at their two ends; this is not proved here.)  It is the Core's
  "pair at which the operators [...] exist" of `def:unit-form`: the transports are the only objects
  of the form whose total definitions involve a choice depending on the pair.
* **The operators of the pair.**  The covariance of `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺`
  (`PairConcrete.Data.H1_gauge`, `PairConcrete.Data.blockOperator_gauge`) is
  `Core/PairOperatorsCovariance.lean`, from that of the averages,
  `Core/SequenceAveragesCovariance.lean`.
* **One argument for every form.**  The covariance is proved once, for the form `unitFormWith`
  of given operators `(Q G₁ Q^*)⁻¹ - 𝖺`, `H₁` and a given current, as an instance of its change of
  variables (`unitFormWith_apply_map`); the form of the unit lattice (`unitForm_gauge`) and the
  form of a step with an independent current (`stepUnitForm_gauge`,
  `Core/StepFormCovariance.lean`) are instances, with the operators intertwined by the transport
  of the pair (`UnitFormData.transport_gauge`).
* **Unfolding.**  The operators `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺` are made locally irreducible in
  the proof of `unitForm_gauge`: the unifier otherwise unfolds them when it compares the data at
  the transformed pair with the transformed pair of the data.
* **`Γ_T` and `C^{(n)}`** are the operator and the inverse of the real quadratic form
  `B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩`; the adjoint action `lieAd` is an isometry of the pairing which
  carries the form at the pair to the form at the transformed pair, so that the operators and the
  inverses are conjugated (`formOperator_map`, `formCovariance_map`), with no positivity.

## References

* Core, `thm:unit-lattice`(iv) and its proof, `def:unit-form`, `lem:average`(iii),
  `thm:propagators`(iii), `def:landau-operators`, `lem:unit-maps`(iv), `eq:current-covariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex SequenceAverages

/-- **The pairing of the functions on the bonds of the layers is invariant** under the
conjugation by the values of a gauge transformation at the bonds (`SFCov.wpair_Ad`). -/
theorem SequenceIndex.pairLB_Ad {S : SeqDom} (u : Site (SequenceAverages.N0 S) → GLN)
    (μ μ' : LBond S → Mat) :
    pairLB S N (fun c ↦ Ad (SFCov.uC S u c) (μ c)) (fun c ↦ Ad (SFCov.uC S u c) (μ' c)) =
      pairLB S N μ μ' :=
  SFCov.wpair_Ad _ _ _ _

namespace WilsonLoop

open GaugeGroup PairConcrete ConcretePairing

/-! ### The data at the transformed pair -/

namespace UnitFormData

variable {L m : ℕ}

/-- **The data of the form at the transformed pair `(U^u, Ad_u J)`** (Core, `thm:unit-lattice`(iv)):
the same sequence, averages, constant, scale and sets. -/
@[simps -fullyApplied]
def gauge (d : UnitFormData N L m) (u : Site (SequenceAverages.N0 d.S) → GLN) :
    UnitFormData N L m :=
  { d with U := d.U.gauge u, J := AdF1 u d.J }

/-- **The values of a gauge transformation of `T^{(0)}` at the sites of `T^{(n)}`**, a gauge
transformation of the unit lattice: at `x` the value of `u` at the fine site `L^n x`
(upstream's `SFCov.ups`). -/
def siteGauge (d : UnitFormData N L m) (u : Site (SequenceAverages.N0 d.S) → GLN) :
    Site (L * m) → GLN :=
  fun x ↦ u (SFCov.ups (hS d.S) d.S.mT d.S.k d.n (x.cast d.nn_eq.symm))

/-- The value of `UnitFormData.siteGauge d u` at `x` is that of `u` at the fine site `L^n x`. -/
@[simp]
theorem siteGauge_apply (d : UnitFormData N L m) (u : Site (SequenceAverages.N0 d.S) → GLN)
    (x : Site (L * m)) :
    d.siteGauge u x = u (SFCov.ups (hS d.S) d.S.mT d.S.k d.n (x.cast d.nn_eq.symm)) :=
  rfl

variable {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- If `u` takes its values in `G`, so does `UnitFormData.siteGauge d u`. -/
theorem siteGauge_mem {G : GaugeGroup N} (hu : ∀ x, u x ∈ G.carrier) (x : Site (L * m)) :
    d.siteGauge u x ∈ G.carrier :=
  hu _

/-- The pair of the transformed data is the transformed pair. -/
@[simp]
theorem pair_gauge : (d.gauge u).pair = d.pair.gauge u :=
  rfl

/-- The functions on the layers do not depend on the pair. -/
@[simp]
theorem embed_gauge : (d.gauge u).embed = d.embed :=
  rfl

/-- **The average `V^{(n)}` is transformed by the values of `u` at the sites of `T^{(n)}`** (Core,
the proof of `thm:unit-lattice`(iv), `lem:average`(iii)), for `u` with values in `G`. -/
theorem config_gauge {G : GaugeGroup N} (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k) :
    (d.gauge u).config = d.config.gauge (d.siteGauge u) := by
  change (MultiscaleAverages.Mpow (hS d.S) d.S.mT d.S.k (Average.InBall d.r) Average.logU
    (d.U.gauge u) d.n).cast d.nn_eq = _
  rw [MultiscaleAverages.Mpow_inBall_gauge _ hu _ hn, Config.cast_gauge]
  rfl

/-- **The functions on the layers are covariant**: the function on the bonds of the layers of
`Ad_v B`, `v` the values of `u` at the sites of `T^{(n)}`, is `Ad_{u_c}` of that of `B`,
`u_c = u(L^{j(c)} c_-)`. -/
theorem embed_siteGauge (B : Form1 N (L * m)) :
    d.embed (AdF1 (d.siteGauge u) B) = fun c ↦ Ad (SFCov.uC d.S u c) (d.embed B c) := by
  funext c
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  by_cases hj : j = d.n
  · subst hj
    rw [embed, layerEmbed_apply_of_scale_eq (c := ⟨(d.n, y, μ), hc⟩) _ rfl,
      layerEmbed_apply_of_scale_eq (c := ⟨(d.n, y, μ), hc⟩) _ rfl]
    simp only [AdF1, siteGauge, Site.cast_symm_cast, Ad_smul]
    rfl
  · rw [embed, layerEmbed_apply_of_scale_ne (c := ⟨(j, y, μ), hc⟩) _ hj,
      layerEmbed_apply_of_scale_ne (c := ⟨(j, y, μ), hc⟩) _ hj]
    simp [Ad]

end UnitFormData

/-! ### The covariance of the form -/

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- **Invariance of the third term of `eq:unit-form`**, `𝐆^{(2)}` (`unitGaugeForm_gauge`), where
the transports of `V^{(n)}` at the blocks of the sites of `𝐆^{(2)}` are means. -/
theorem unitGaugeForm_config_gauge (hd : d.config.HasBlockMeanTransports L d.gaugeSites)
    (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k) (B B' : Form1 N (L * m)) :
    unitGaugeForm L (d.gauge u).config d.gaugeSites (AdF1 (d.siteGauge u) B)
        (AdF1 (d.siteGauge u) B') =
      unitGaugeForm L d.config d.gaugeSites B B' := by
  rw [UnitFormData.config_gauge hu hn]
  exact unitGaugeForm_gauge hd _ (fun _ _ ↦ UnitFormData.siteGauge_mem hu _) B B'

omit [NeZero N] in
/-- **The embedding of `h C̃^{(2)}(B, B')` is covariant**: at `(Ad_v B, Ad_v B')` and the
transformed data it is `Ad_{u_c}` of that at `(B, B')`, `v` the values of `u` at the sites of
`T^{(n)}` (`unitC2Bilin_gauge`, `unitH_gauge`, `UnitFormData.embed_siteGauge`). -/
theorem UnitFormData.embed_unitH_unitC2Bilin_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    (B B' : Form1 N (L * m)) :
    (d.gauge u).embed (unitH (d.gauge u).r L (d.gauge u).config (d.gauge u).sets.coarse
        (unitC2Bilin (d.gauge u).r L (d.gauge u).config (AdF1 (d.siteGauge u) B)
          (AdF1 (d.siteGauge u) B'))) =
      SFCov.AdLFunLE (SFCov.uC d.S u)
        (d.embed (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B'))) := by
  have hv := UnitFormData.siteGauge_mem (d := d) hu
  have hC2 : unitC2Bilin d.r L (d.config.gauge (d.siteGauge u)) (AdF1 (d.siteGauge u) B)
      (AdF1 (d.siteGauge u) B') =
      RelativeAverage.AdF (d.siteGauge u ∘ scaleSite L) (unitC2Bilin d.r L d.config B B') := by
    funext μ y
    exact unitC2Bilin_gauge _ _ B B' μ y (hv _)
  change d.embed (unitH d.r L (d.gauge u).config d.sets.coarse
    (unitC2Bilin d.r L (d.gauge u).config (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B'))) = _
  rw [UnitFormData.config_gauge hu hn, hC2, unitH_gauge _ _ _ (fun c _ ↦ hv _),
    RelativeAverage.AdF_eq_AdF1, UnitFormData.embed_siteGauge]
  rfl

omit [NeZero N] in
/-- **The form of the unit lattice for given operators and a current under the gauge action**
(Core, the proof of `thm:unit-lattice`(iv)): if the operators `Bop'`, `H₁'` are the conjugates of
`Bop`, `H₁` by the adjoint action of `u` at the sites of `T^{(0)}` and at the bonds of the layers,
then `unitFormWith` at the transformed data, `Bop'`, `H₁'`, `Ad_u j` and `(Ad_v B, Ad_v B')` is
`unitFormWith` at the data, `Bop`, `H₁`, `j` and `(B, B')`, `v` the values of `u` at the sites of
`T^{(n)}` (`UnitFormData.siteGauge`).  The form of the unit lattice (`unitForm_gauge`) and the
form of a step with an independent current are its instances. -/
theorem unitFormWith_gauge (hd : d.config.HasBlockMeanTransports L d.gaugeSites)
    (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k) {Bop Bop' : Module.End ℂ (LBond d.S → Mat)}
    {H₁ H₁' : (LBond d.S → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S)}
    (hB : Bop' = (SFCov.AdLFunLE (SFCov.uC d.S u)).conj Bop)
    (hH : H₁' = (SFCov.AdLFunLE (SFCov.uC d.S u)).arrowCongr (SFCov.AdL1LE d.S u) H₁)
    (j : Form1 N (SequenceAverages.N0 d.S)) (B B' : Form1 N (L * m)) :
    unitFormWith (d.gauge u) Bop' H₁' (AdF1 u j) (AdF1 (d.siteGauge u) B)
        (AdF1 (d.siteGauge u) B') =
      unitFormWith d Bop H₁ j B B' := by
  refine unitFormWith_apply_map (d := d) (d' := d.gauge u) (AdF1 (d.siteGauge u)) (fun B B' ↦ ?_)
    (fun B B' ↦ ?_) (unitGaugeForm_config_gauge hd hu hn) B B'
  · refine unitFormBlockWith_apply_map (d := d) (d' := d.gauge u) _
      (SFCov.AdLFunLE (SFCov.uC d.S u)) (c₁ := 1) (c₂ := 1) (c₃ := 1) (fun f g ↦ ?_) ?_
      (fun B ↦ ?_) (by norm_num) B B'
    · rw [one_mul]
      exact SequenceIndex.pairLB_Ad u f g
    · rw [one_smul]
      exact hB
    · rw [one_smul]
      exact UnitFormData.embed_siteGauge B
  · refine unitFormCurrentWith_apply_map (d := d) (d' := d.gauge u) _
      (SFCov.AdLFunLE (SFCov.uC d.S u)) (SFCov.AdL1LE d.S u) (c₁ := 1) (c₂ := 1) (fun A ↦ ?_) hH
      (fun B B' ↦ ?_) (one_mul 1) B B'
    · rw [one_mul]
      exact RetainedVariational.pairForm1_gauge d.S u A j
    · rw [one_smul]
      exact UnitFormData.embed_unitH_unitC2Bilin_gauge hu hn B B'

omit [NeZero (L * m)] in
/-- **The transport of the pair of the data under the gauge action** (Core,
`thm:propagators`(iii)): at a pair at which the transports read by the operators are means, for
`u` with values in `G`, the adjoint actions of `u` at the sites of `T^{(0)}`, at the points of `𝐁`
and at the bonds of the layers form a `Data.Transport` from the pair to the transformed pair, the
averages of the data being those of the Core (`Average.inBall_conj_of_mem`,
`Average.logU_conj`). -/
theorem UnitFormData.transport_gauge (hd : d.pair.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier) :
    d.pair.Transport hG (d.gauge u).pair (SFCov.AdLFunLE u) (SFCov.AdL1LE d.S u)
      (SFCov.AdLFunLE (SFCov.uB d.S u)) (SFCov.AdLFunLE (SFCov.uC d.S u)) :=
  (hd.averagesCovariant_of_mem Average.inBall_conj_of_mem (fun g _ W _ ↦ Average.logU_conj g W)
    hu).transport hG fun x ↦ GaugeGroup.carrier_le_lieCStabilizer (hu x)

/- The operators of the pair are compared through their arguments, not unfolded: the unifier
otherwise unfolds them when it compares the data at the transformed pair with the transformed pair
of the data. -/
attribute [local irreducible] H1 blockOperator in
/-- **`thm:unit-lattice`(iv) for the form**: at a pair at which the transports read by the form
are means (`UnitFormData.HasMeanTransports`), under a gauge transformation `u` of `T^{(0)}` with
values in `G`, `Δ^{(n)}_{(U^u, Ad_u J)}(Ad_v B, Ad_v B') = Δ^{(n)}_{(U, J)}(B, B')`, `v` the
values of `u` at the sites of `T^{(n)}` (`UnitFormData.siteGauge`). -/
theorem unitForm_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (B B' : Form1 N (L * m)) :
    unitForm hG (d.gauge u) (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') =
      unitForm hG d B B' := by
  have ht := UnitFormData.transport_gauge hG hd.pair hu
  exact unitFormWith_gauge hd.gaugeSites hu hn ht.blockOperator_eq ht.H1_eq d.J B B'

omit [NeZero N] in
/-- **Covariance of the projection `C` of the data** (`unitProj_gauge`). -/
theorem UnitFormData.proj_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    (B : Form1 N (L * m)) :
    (d.gauge u).proj (AdF1 (d.siteGauge u) B) = AdF1 (d.siteGauge u) (d.proj B) := by
  rw [proj_apply, proj_apply, config_gauge hu hn, gauge_sets, gauge_r]
  exact unitProj_gauge _ _ _ (fun _ ↦ siteGauge_mem hu _) B

omit [NeZero N] in
/-- **The real form `B̃ ↦ Re β(C B̃, C B̃)` of a covariant form is invariant** under the adjoint
action on the functions on `T` with values in `𝔤`: if `β'(Ad_v B, Ad_v B') = β(B, B')`, `v` the
values of `u` at the sites of `T^{(n)}`, then `lieQuadForm` of `β'` at the transformed data and
`Ad_v B̃` is that of `β` at the data and `B̃` (`lieForm_lieAd`, `UnitFormData.proj_gauge`). -/
theorem lieQuadForm_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    {β β' : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβ : ∀ B B', β' (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') = β B B')
    (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    lieQuadForm hG β' (d.gauge u).proj T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      lieQuadForm hG β d.proj T B := by
  rw [lieQuadForm_apply, lieQuadForm_apply, lieForm_lieAd, UnitFormData.proj_gauge hu hn, hβ]

/-- **Invariance of the real form `B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩`** under the adjoint action on the
functions on `T` with values in `𝔤`. -/
theorem unitRealForm_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    unitRealForm hG (d.gauge u) T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      unitRealForm hG d T B :=
  lieQuadForm_gauge hG hu hn (unitForm_gauge hG hd hu hn) T B

/-- **`thm:unit-lattice`(iv) for `Γ_T`**: `Γ'_T Ad_v = Ad_v Γ_T` on the functions on every set `T`
of bonds with values in `𝔤`. -/
theorem unitGamma_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    unitGamma hG (d.gauge u) T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      lieAd hG T (UnitFormData.siteGauge_mem hu) (unitGamma hG d T B) :=
  formOperator_map _ fluctPairing_lieAd (unitRealForm_gauge hG hd hu hn T) B

/-- **`thm:unit-lattice`(iv) for the covariance**: `C'^{(n)} Ad_v = Ad_v C^{(n)}` on the functions
on every set `T` of bonds with values in `𝔤` (`C^{(n)}(Λ)` for `T = 𝖻^*(Λ)`). -/
theorem unitCovariance_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    unitCovariance hG (d.gauge u) T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      lieAd hG T (UnitFormData.siteGauge_mem hu) (unitCovariance hG d T B) :=
  formCovariance_map _ fluctPairing_lieAd (unitRealForm_gauge hG hd hu hn T) B

end Form

end WilsonLoop

end CoreLean
