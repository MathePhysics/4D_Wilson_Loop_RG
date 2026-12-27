module

public import CoreLean.WilsonLoop.Core.AxialStraightAverages
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The averages of a field with given data in the axial gauge — `cor:axial-straight`

Core `cor:axial-straight` compares the averages `M^i(U)`, `i ≤ j`, of a field in the axial gauge
with the averages `M^i(Q^{s*}_j M^j(U))` of the straight extension of its own average of the order
`j`.  The Core applies it to fields whose averages of the order `j` are known data: in the proof of
`lem:localised-background`, "the function `B`", to the minimal configuration `U_{n+1}` of a
sequence of domains, with `j = n + 1` in `Ω_{n+1}` and `j = n` in `Ω_n \ Ω_{n+1}`, "because
`M^{n+1}(U_{n+1})(c') = V_{n+1}(c')`"; and in the proofs of `prop:chain-regular` and
`lem:join-plaquettes` to fields whose data are known on a union of blocks in the layer `j`.  This
file states the corollary in these forms.

## Main statements

* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_straightExt_le_of_eq`:
  **`cor:axial-straight` with given data**: the field `A` of `T^{(j)}` need agree with `M^j(U)` at
  the bonds of the union of blocks only.
* `CoreLean.WilsonLoop.DomainSeq.isUnion_inter_sdiff`: for `W ⊇ Ω₁` the layer `W ∩ (Ω_j \ Ω_{j+1})`
  is a union of blocks of points of `T^{(j)}`.
* `exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset`:
  **`cor:axial-straight` on a union of blocks in a layer of a sequence of domains**, for a field of
  the constraint set `𝔘_W(α) ∩ 𝔙_W(V)` in the axial gauge of the sequence, at the bonds with both
  ends in a union of blocks of points of `T^{(j)}` in `W ∩ (Ω_j \ Ω_{j+1})`.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet`:
  **`cor:axial-straight` on a layer of a sequence of domains**, for a field of the constraint set
  `𝔘_W(α) ∩ 𝔙_W(V)` in the axial gauge of the sequence, at the bonds with both ends in
  `W ∩ (Ω_j \ Ω_{j+1})`.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_le_of_mem_constraintSet`: two such fields,
  of two sequences, with the same data on a union of blocks in the layers `j` of both, have averages
  within `C_s (α + α')` at the bonds with both ends there.

## References

* Core, `cor:axial-straight`, `lem:chain-transport`(iii), `lem:localised-background`,
  `lem:join-plaquettes`, `prop:chain-regular`, `def:axial-gauge`, `def:regular-fields`,
  `def:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

variable [NeZero N]

/-- **`cor:axial-straight` with given data** (Core, as it is applied in the proof of
`lem:localised-background`): there are numbers `C_s ≥ 1` and `c_s > 0`, depending on `G` and `r_G`
only (in the proof, those of the corollary, `exists_bondDeviation_fieldAverage_straightExt_le`),
such that for every field `A` of `T^{(j)}` which agrees with `M^j(U)` at the bonds of `T^{(j)}` with
both ends in the union `R` of blocks, and at the bonds of `T^{(i)}` with both ends in `R`, `i ≤ j`,
the average `M^i(U)` deviates from `M^i(Q^{s*}_j A)` by at most `C_s α`.  The averages of the
straight extension read `A` at these bonds only (`EqOnBondsIn.straightExt`,
`EqOnBondsIn.eqOnBondsUpTo_averages`). -/
theorem exists_bondDeviation_fieldAverage_straightExt_le_of_eq (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃j : ℕ⦄
      (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size)
      (A : GField G (S.cellNum j)) ⦃α : ℝ⦄, 0 ≤ α → α ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U n x = 1) →
      EqOnBondsIn (n := S.cellNum j) ((S.cells j hj).pointsIn R) (fieldAverage S hr j hj U) A →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ R →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R →
        bondDeviation (fieldAverage S hr i (hij.trans hj) U)
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A)) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t j hj R hR U A α hα hαc hplaq hchain hA i hij c hc hc' ↦ ?_⟩
  have h := Data.eqOnBondsUpTo_iff.1 ((hA.straightExt hR).eqOnBondsUpTo_averages hr hR) i
    (hij.trans hj) hij c (mem_bondsIn.2 ⟨CubeGrid.mem_pointsIn.2 hc, CubeGrid.mem_pointsIn.2 hc'⟩)
  rw [Data.averages_apply_of_le hr _ (hij.trans hj),
    Data.averages_apply_of_le hr _ (hij.trans hj)] at h
  exact (bondDeviation_congr rfl h.symm).trans_le
    (H t hj hR U hα hαc hplaq hchain hij c hc hc')

omit [NeZero N] [CompactSpace G.carrier] in
/-- A bond of `T^{(j)}` with both ends in `Ω_j \ Ω_{j+1}` is a bond of the layer `j`. -/
theorem DomainSeq.mem_layerBonds_of_mem_sdiff {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
    (h₁ : (S.cells j hj).centre b.2 ∈ D.Ω j \ D.Ω (j + 1))
    (h₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j \ D.Ω (j + 1)) :
    b ∈ D.layerBonds j hj :=
  D.mem_layerBonds.2 ⟨Or.inl (mem_sdiff.1 h₁).1, (mem_sdiff.1 h₁).2, (mem_sdiff.1 h₂).2⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The layer `Ω_j \ Ω_{j+1}` in a set `W ⊇ Ω₁` is a union of blocks** of points of `T^{(j)}`:
for `j ≥ 1` it lies in `Ω₁ ⊆ W`, and for `j = 0` the blocks are the sites. -/
theorem DomainSeq.isUnion_inter_sdiff {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) {W : Finset (Site S.size)} (hW : D.Ω 1 ⊆ W) {j : ℕ} (hj : j ≤ S.k) :
    (S.cells j hj).IsUnion (W ∩ (D.Ω j \ D.Ω (j + 1))) := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact CubeGrid.isUnion_of_side_eq_one (by rw [Scales.cells_side, pow_zero]) _
  · rw [inter_eq_right.2 (sdiff_subset.trans ((D.Ω_anti h0).trans hW))]
    exact (D.isUnion_cells hj).sdiff (D.isUnion_cells_succ hj)

/-- **`cor:axial-straight` on a union of blocks in a layer of a sequence of domains** (Core, as it
is applied in the proofs of `lem:localised-background`, "the function `B`", and of
`lem:join-plaquettes`, "The data"): there are numbers `C_s ≥ 1` and `c_s > 0`, depending on `G` and
`r_G` only, with the following property.  Let `𝔱` be the rule `ax` or the rule `m`
(`TransportRule.ofRetained`), `D` a sequence of domains, `W` a set of sites, and `U` a field on `W`
of the constraint set `𝔘_W(α) ∩ 𝔙_W(V)`, `0 ≤ α ≤ c_s`, in the axial gauge of `D`.  Let `X` be a
union of blocks of points of `T^{(j)}` in `W ∩ (Ω_j \ Ω_{j+1})`, and `A` a field of `T^{(j)}` which
agrees with the datum `V_j` at the bonds with both ends in `X`.  Then for `i ≤ j` and every bond `c`
of `T^{(i)}` with both ends in `X`, the average `M^i(U)` deviates from `M^i(Q^{s*}_j A)` by at most
`C_s α` at `c`.

On `X` the plaquettes of `U` are at most `α (a₀/a_j)²`, the chains have the length `j`, so that
their transports are trivial, and `M^j(U)` is the datum `V_j`, the bonds with both ends in `X`
being bonds of the layer `j`. -/
theorem exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃e : ℕ⦄
      ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      (D : DomainSeq S e he R) ⦃W : Finset (Site S.size)⦄ ⦃V : Data G S⦄ ⦃α : ℝ⦄, 0 ≤ α →
      α ≤ cs → ∀ U ∈ constraintSet hr D W hG α V,
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ ⦃j : ℕ⦄ (hj : j ≤ S.k) ⦃X : Finset (Site S.size)⦄, (S.cells j hj).IsUnion X →
      X ⊆ W ∩ (D.Ω j \ D.Ω (j + 1)) → ∀ ⦃A : GField G (S.cellNum j)⦄,
      EqOnBondsIn ((S.cells j hj).pointsIn X) (V j) A →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ X →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ X →
        bondDeviation (fieldAverage S hr i (hij.trans hj) (U.extend V.background))
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A)) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t e he R D W V α hα hαc U hU hax j hj X hX hXW A hA ↦ ?_⟩
  refine H t hj hX (U.extend V.background) A hα hαc (fun x ν ρ hx ↦ ?_) (fun x hx n hn ↦ ?_)
    fun b hb ↦ ?_
  · exact plaqDev_extend_le_of_mem_regularFields D hG hα hU.1 _ hj
      (hx.trans (hXW.trans (inter_subset_inter_left sdiff_subset)))
  · exact hax x n (hn.trans_eq (D.mem_sdiff_iff_eq_sc.1 (mem_inter.1 (hXW hx)).2))
  · obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    obtain ⟨hbW, hbΩ⟩ := mem_inter.1 (hXW (CubeGrid.mem_pointsIn.1 hb₁))
    obtain ⟨hbW', hbΩ'⟩ := mem_inter.1 (hXW (CubeGrid.mem_pointsIn.1 hb₂))
    exact (hU.2 j hj b (D.mem_layerBonds_of_mem_sdiff hbΩ hbΩ') hbW hbW').trans (hA b hb)

/-- **`cor:axial-straight` on a layer of a sequence of domains** (Core, the proof of
`lem:localised-background`, "the function `B`"): there are numbers `C_s ≥ 1` and `c_s > 0`,
depending on `G` and `r_G` only, with the following property.  Let `𝔱` be the rule `ax` or the
rule `m` (`TransportRule.ofRetained`), `D` a sequence of domains, `W ⊇ Ω₁` a set of sites, and `U` a
field on `W` of the constraint set `𝔘_W(α) ∩ 𝔙_W(V)`, `0 ≤ α ≤ c_s`, in the axial gauge of `D`.  Let
`A` be a field of `T^{(j)}` which agrees with the datum `V_j` at the bonds of the layer `j` in `W`.
Then for `i ≤ j` and every bond `c` of `T^{(i)}` with both ends in `W ∩ (Ω_j \ Ω_{j+1})`, the
average `M^i(U)` deviates from `M^i(Q^{s*}_j A)` by at most `C_s α` at `c`.

The set `W ∩ (Ω_j \ Ω_{j+1})` is a union of blocks of points of `T^{(j)}`
(`DomainSeq.isUnion_inter_sdiff`), and the bonds with both ends in it are bonds of the layer `j`
in `W` (`exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset`). -/
theorem exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃e : ℕ⦄
      ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      (D : DomainSeq S e he R) ⦃W : Finset (Site S.size)⦄,
      D.Ω 1 ⊆ W → ∀ ⦃V : Data G S⦄ ⦃α : ℝ⦄, 0 ≤ α → α ≤ cs →
      ∀ U ∈ constraintSet hr D W hG α V,
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ ⦃j : ℕ⦄ (hj : j ≤ S.k) ⦃A : GField G (S.cellNum j)⦄, D.EqOnLayer W j hj (V j) A →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ W ∩ (D.Ω j \ D.Ω (j + 1)) →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ W ∩ (D.Ω j \ D.Ω (j + 1)) →
        bondDeviation (fieldAverage S hr i (hij.trans hj) (U.extend V.background))
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A)) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t e he R D W hW V α hα hαc U hU hax j hj A hA ↦
    H t D hα hαc U hU hax hj (D.isUnion_inter_sdiff hW hj) Subset.rfl fun b hb ↦ ?_⟩
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  obtain ⟨hbW, hbΩ⟩ := mem_inter.1 (CubeGrid.mem_pointsIn.1 hb₁)
  obtain ⟨hbW', hbΩ'⟩ := mem_inter.1 (CubeGrid.mem_pointsIn.1 hb₂)
  exact hA b (D.mem_layerBonds_of_mem_sdiff hbΩ hbΩ') hbW hbW'

/-- **Two fields with the same data on a union of blocks in a layer have close averages there**
(Core, the proof of `lem:join-plaquettes`, "The data"): there are numbers `C_s ≥ 1` and `c_s > 0`,
depending on `G` and `r_G` only, with the following property.  Let `U` and `U'` be fields of the
constraint sets `𝔘_W(α) ∩ 𝔙_W(V)` and `𝔘_{W'}(α') ∩ 𝔙_{W'}(V')` of two sequences of domains `D` and
`D'`, in their axial gauges, `0 ≤ α, α' ≤ c_s`.  Let `X` be a union of blocks of points of
`T^{(j)}` in the layers `j` of both, `X ⊆ W ∩ (Ω_j \ Ω_{j+1})` and `X ⊆ W' ∩ (Ω'_j \ Ω'_{j+1})`, on
whose bonds the data agree, `V_j = V'_j`.  Then for `i ≤ j` and every bond `c` of `T^{(i)}` with
both ends in `X`, the averages `M^i(U)` and `M^i(U')` deviate by at most `C_s (α + α')` at `c`.

Both are within `C_s α` and `C_s α'` of the average of the straight extension `Q^{s*}_j V_j`
(`exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset`). -/
theorem exists_bondDeviation_fieldAverage_le_of_mem_constraintSet (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t t' : RetainedGauge.TransportRule)
      ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ (D : DomainSeq S e he R) ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄
      (D' : DomainSeq S e' he' R') ⦃W W' : Finset (Site S.size)⦄ ⦃V V' : Data G S⦄ ⦃α α' : ℝ⦄,
      0 ≤ α → α ≤ cs → 0 ≤ α' → α' ≤ cs →
      ∀ U ∈ constraintSet hr D W hG α V,
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ U' ∈ constraintSet hr D' W' hG α' V',
        D'.IsAxialGaugeOn W' (TransportRule.ofRetained S hr hG t') hr V' U' →
      ∀ ⦃j : ℕ⦄ (hj : j ≤ S.k) ⦃X : Finset (Site S.size)⦄, (S.cells j hj).IsUnion X →
      X ⊆ W ∩ (D.Ω j \ D.Ω (j + 1)) → X ⊆ W' ∩ (D'.Ω j \ D'.Ω (j + 1)) →
      EqOnBondsIn ((S.cells j hj).pointsIn X) (V j) (V' j) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ X →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ X →
        bondDeviation (fieldAverage S hr i (hij.trans hj) (U.extend V.background))
          (fieldAverage S hr i (hij.trans hj) (U'.extend V'.background)) c ≤
          ENNReal.ofReal (Cs * (α + α')) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t t' e he R D e' he' R' D' W W' V V' α α' hα hαc hα' hαc' U hU
    hax U' hU' hax' j hj X hX hXW hXW' hV i hij c hc hc' ↦ ?_⟩
  have h := H t D hα hαc U hU hax hj hX hXW (EqOnBondsIn.refl _ _) hij c hc hc'
  have h' := H t' D' hα' hαc' U' hU' hax' hj hX hXW' hV.symm hij c hc hc'
  rw [bondDeviation_comm] at h'
  calc _ ≤ _ := bondDeviation_le_add _ _ _ c
    _ ≤ ENNReal.ofReal (Cs * α) + ENNReal.ofReal (Cs * α') := add_le_add h h'
    _ = ENNReal.ofReal (Cs * (α + α')) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]

end WilsonLoop

end CoreLean
