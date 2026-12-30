module

public import CoreLean.WilsonLoop.Core.CollectedRegular
public import CoreLean.WilsonLoop.Core.DerivedFamily
public import CoreLean.WilsonLoop.Core.TermsOnLink

@[expose] public section

/-!
# The collected families of a scale and their sum

Core (`BALABAN_CORE.tex`), `eq:collected-step`: the collected families of the scales `j` with `m_j = j + D_j = m` are added. Their sum is a family of terms
at scale `m` on the pairs of the constructions, read on the torus of a sequence of domains.

* `RegularFamily.IsRegularAlong.sum`, `RegularFamily.sumCovariant_sum`: finite sums of families.
* `RTermFamily.collectedInto`: the collected family of a scale `j`, read at the scale `m = j + D`.
* `RTermFamily.fullPairs`: the pairs at whose restrictions all the terms are defined.
* `RTermFamily.IsDefinedOnDeep`: the terms are defined at the pairs which are joined within `𝔈_j(X^{∼w}; θρ)`; `RTermFamily.IsBounded.restrict_mem`: **then they are defined at the
  restrictions of the pairs of the constructions of every scale `m ≥ j + D_j`** (`prop:deep-membership`).
* `collectedFamilies`: the sum of the collected families of a scale; `collectedTermsOn`: **the family on the torus**; `collectedTermsOn_im`: its terms are
  real at the real pairs; `collectedFamilies_continuous`: they are continuous in a parameter.
-/

open Finset
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField SupportCont RetainedVariational Cubes

variable {N : ℕ}

/-! ### Finite sums of families -/

section Sums

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N} {ι : Type*} [Fintype ι]

/-- The sum of finitely many families of terms. -/
def RegularFamily.sum (E : ι → RegularFamily N π c) : RegularFamily N π c := ⟨fun X q z => ∑ i, E i X q z⟩

/-- **A finite sum of families of regular terms on one class of pairs** is such a family, with the sum of the constants. -/
theorem RegularFamily.IsRegularAlong.sum {E : ι → RegularFamily N π c} {𝔒 : PairSetsOver N π} {e : ι → ℝ} {κ : ℝ} (hE : ∀ i, (E i).IsRegularAlong G 𝔒 (e i) κ) :
    (RegularFamily.sum E).IsRegularAlong G 𝔒 (∑ i, e i) κ where
  holomorphicAlong X hX z hz U φ hφ hol hm := DifferentiableOn.fun_sum fun i _ => (hE i).holomorphicAlong X hX z hz U φ hφ hol hm
  interior_local X hX z hz q hq q' hq' h := sum_congr rfl fun i _ => (hE i).interior_local X hX z hz q hq q' hq' h
  gauge_invariant X hX z hz q hq hr w hw hq' := sum_congr rfl fun i _ => (hE i).gauge_invariant X hX z hz q hq hr w hw hq'
  norm_le X hX z hz q hq := (norm_sum_le _ _).trans ((sum_le_sum fun i _ => (hE i).norm_le X hX z hz q hq).trans (sum_mul _ _ _).ge)
  translationCovariant X hX hs u z hz z' hz' q U hq hq' := sum_congr rfl fun i _ => (hE i).translationCovariant X hX hs u z hz z' hz' q U hq hq'
  permutationCovariant σ X hX z hz z' hz' q U hq hr hq' := sum_congr rfl fun i _ => (hE i).permutationCovariant σ X hX z hz z' hz' q U hq hr hq'

end Sums

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

/-- The sums of a finite sum of families are covariant if those of the families are. -/
theorem RegularFamily.sumCovariant_sum {ι : Type*} [Fintype ι] {hG : G.LieInput} {j : ℕ} {hj : j ≤ C.k} {a : ℝ} {𝔘 : PairSets N (C.pi j hj)}
    {E : ι → RegularFamily N (C.pi j hj) (C.cells j hj)} (hE : ∀ i, (E i).SumCovariant hG hj a 𝔘) :
    (RegularFamily.sum E).SumCovariant hG hj a 𝔘 := by
  classical
  choose ε hε h using hE
  obtain ⟨ε₀, hε₀, hle⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ i, ε₀ ≤ ε i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => hι.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
      exact ⟨ε i₀, hε i₀, hi₀⟩
  refine ⟨ε₀, hε₀, fun r U U' hU hU' h1 h2 => ?_⟩
  have e : ∀ V : Config N C.size, ∑ z, (RegularFamily.sum E).sumIn (C.spacing 0) hG univ V z = ∑ i, ∑ z, (E i).sumIn (C.spacing 0) hG univ V z := fun V =>
    (sum_congr rfl fun z _ => sum_comm).trans sum_comm
  rw [e, e]
  exact sum_congr rfl fun i _ => h i r U U' (hU.mono (hle i)) hU' h1 h2

/-- The covariance of the sums on a class gives that on every smaller class. -/
theorem RegularFamily.SumCovariant.mono {hG : G.LieInput} {j : ℕ} {hj : j ≤ C.k} {a : ℝ} {𝔘 𝔓 : PairSets N (C.pi j hj)}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} (hE : E.SumCovariant hG hj a 𝔘) (h : ∀ X, 𝔓 X ⊆ 𝔘 X) : E.SumCovariant hG hj a 𝔓 :=
  let ⟨ε, hε, H⟩ := hE
  ⟨ε, hε, fun r U U' hU hU' h1 h2 => H r U U' hU hU' (fun X hX => h X (h1 X hX)) fun X hX => h X (h2 X hX)⟩

/-! ### The collected family at its scale -/

section Collected

variable {j : ℕ} {hj : j ≤ C.k}

/-- **The collected family of the scale `j`, read at the scale `m = j + D`.** -/
def RTermFamily.collectedInto (R : RTermFamily N (C.pi j hj)) {m D : ℕ} (h : j + D = m) (hm : m ≤ C.k) : RegularFamily N (C.pi m hm) (C.cells m hm) :=
  match m, h, hm with
  | _, rfl, hm => R.collectedFamily D hm

/-- The pairs on a set at whose restrictions all the terms are defined. -/
def RTermFamily.fullPairs (R : RTermFamily N (C.pi j hj)) (Y : Finset (Site C.size)) : Set (PairOn N Y) :=
  {q | ∀ X, IsConn X → ∀ hs : R.sites X ⊆ Y, q.restrict hs ∈ R.domain X}

omit [NeZero N] in
/-- The collected family is a family of regular terms at its scale (`RTermFamily.IsBounded.collectedFamily_isRegularAlong`). -/
theorem RTermFamily.IsBounded.collectedInto_isRegularAlong (hL : 28 ≤ C.L) {R : RTermFamily N (C.pi j hj)}
    {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid C.size} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r ϱ κ) (hϱ : 0 ≤ ϱ)
    (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) {m D : ℕ} (hD : 2 ≤ D) (h : j + D = m) (hm : m ≤ C.k)
    (hr : r.side ∣ (C.pi m hm).side)
    {𝔒 : PairSetsOver N (C.pi m hm)} (h𝔓 : ∀ Xh, overPairs 𝔒 Xh ⊆ R.fullPairs ((C.pi m hm).unionSites Xh)) :
    (R.collectedInto h hm).IsRegularAlong G 𝔒 (2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * D) * ϱ) (23 / 20 * κ) := by
  subst h
  exact hR.collectedFamily_isRegularAlong hL hϱ hκ (by omega) (fun _ => hD) hm hr
    fun Xh _ q hq X hX hs => h𝔓 Xh hq X (CubeSystem.mem_collectedFrom.1 hX).1 hs

omit [NeZero N] in
/-- The collected family does not depend on the second entry at the bonds which are not interior. -/
theorem RTermFamily.IsBounded.collectedInto_eqInner {R : RTermFamily N (C.pi j hj)} {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))}
    {r : CubeGrid C.size} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r ϱ κ) {m D : ℕ} (h : j + D = m) (hm : m ≤ C.k) (Xh : Finset (C.pi m hm).Idx)
    {q q' : PairOn N ((C.pi m hm).unionSites Xh)} (hq : q.EqInner q') (z : (C.cells m hm).Idx) :
    R.collectedInto h hm Xh q z = R.collectedInto h hm Xh q' z := by
  subst h
  refine congrArg (_ * ·) (sum_congr rfl fun X hX => ?_)
  by_cases hs : R.sites X ⊆ (C.pi (j + D) hm).unionSites Xh
  · rw [R.valueOn_eq hs, R.valueOn_eq hs]
    exact (hR.interior_local X (mem_domains.2 (CubeSystem.mem_collectedFrom.1 hX).1) _ _
      ⟨funext fun b => congrFun hq.1 _, fun b hb => hq.2 _ (innerBondsIn_mono hs hb)⟩).2
  · rw [RTermFamily.valueOn, RTermFamily.valueOn, dite_eq_right hs, dite_eq_right hs]

omit [NeZero N] in
/-- The collected family of a family of real terms is real at the real pairs. -/
theorem RTermFamily.collectedInto_im {R : RTermFamily N (C.pi j hj)} (hR : R.IsRealOnReal G) {m D : ℕ} (h : j + D = m) (hm : m ≤ C.k)
    (Xh : Finset (C.pi m hm).Idx) {q : PairOn N ((C.pi m hm).unionSites Xh)} (hq : q ∈ R.fullPairs ((C.pi m hm).unionSites Xh)) (hr : q.IsReal G)
    (z : (C.cells m hm).Idx) : (R.collectedInto h hm Xh q z).im = 0 := by
  subst h
  have h1 : ∀ X ∈ C.collectedFrom j D hm Xh, (R.valueOn X q).im = 0 := fun X hX => by
    by_cases hs : R.sites X ⊆ (C.pi (j + D) hm).unionSites Xh
    · rw [R.valueOn_eq hs]
      exact hR X _ (hq X (CubeSystem.mem_collectedFrom.1 hX).1 hs) fun b => hr ⟨b.1, bondsIn_mono hs b.2⟩
    · rw [RTermFamily.valueOn, dite_eq_right hs, Complex.zero_im]
  show (((((C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh)).card : ℂ)⁻¹ * ∑ X ∈ C.collectedFrom j D hm Xh, R.valueOn X q)).im = 0
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum, sum_eq_zero h1, mul_zero]

/-- The family with the width and the domains of `R` and with other terms. -/
def RTermFamily.withFun (R : RTermFamily N (C.pi j hj)) (f : ∀ X, PairOn N (R.sites X) → ℂ) : RTermFamily N (C.pi j hj) := { R with toFun := f }

omit [NeZero N] in
/-- **The collected family is continuous in a parameter** at the real pairs if the terms are continuous at every real pair at which they are defined
(`thm:collected-step`(iv)). -/
theorem RTermFamily.collectedInto_continuous {Pm : Type*} [TopologicalSpace Pm] {R : RTermFamily N (C.pi j hj)} {f : Pm → ∀ X, PairOn N (R.sites X) → ℂ}
    (hf : ∀ X, ∀ q ∈ R.domain X, q.IsReal G → Continuous fun t => f t X q) {m D : ℕ} (h : j + D = m) (hm : m ≤ C.k) (Xh : Finset (C.pi m hm).Idx)
    {q : PairOn N ((C.pi m hm).unionSites Xh)} (hq : q ∈ R.fullPairs ((C.pi m hm).unionSites Xh)) (hr : q.IsReal G) (z : (C.cells m hm).Idx) :
    Continuous fun t => (R.withFun (f t)).collectedInto h hm Xh q z := by
  subst h
  refine continuous_const.mul (continuous_finsetSum _ fun X hX => ?_)
  by_cases hs : R.sites X ⊆ (C.pi (j + D) hm).unionSites Xh
  · refine (hf X _ (hq X (CubeSystem.mem_collectedFrom.1 hX).1 hs) fun b => hr ⟨b.1, bondsIn_mono hs b.2⟩).congr fun t => ?_
    exact ((R.withFun (f t)).valueOn_eq hs q).symm
  · refine (continuous_const (y := (0 : ℂ))).congr fun t => ?_
    have hs' : ¬(R.withFun (f t)).sites X ⊆ (C.pi (j + D) hm).unionSites Xh := hs
    rw [RTermFamily.valueOn, dite_eq_right hs']

end Collected

/-! ### The domains of the terms -/

section Deep

variable {he : C.eM ≤ C.mT} {Rr : ℕ} [NeZero Rr] (D : DomainSeq C.toScales C.eM he Rr) {hG : G.LieInput} {Q : PairSetting hG D.toSeqDom}
  {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ 𝓒 : Set (Root D.toSeqDom N)} {j : ℕ} {hj : j ≤ C.k}

/-- **The terms of the family are defined at the pairs which are joined to real pairs within `𝔈_j(X^{∼w}; θρ)`** (`prop:chain-membership`, with the continuation along
a formation in `def:other-terms`), for the labels in whose domain `Ω_j` the set `X^{∼w}` is interior; the hypothesis of `thm:collected-step`. -/
def RTermFamily.IsDefinedOnDeep (R : RTermFamily N (C.pi j hj)) (Q : PairSetting hG D.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D.toSeqDom N)) (s : PairSize := .strict) : Prop :=
  ∀ X, IsConn X → ∀ (P : PairData D.toSeqDom N) (F : BaseForms N D.toSeqDom), JoinedToReal G (formedSet Q ρ 𝓡 s) (P, F) → P.IsInterior →
    P.IsSeparated → P.j = j → P.X = C.toTorus (R.sites X) →
      (pairOnEquiv (D.ef_preimage_toTorus (R.sites X))).symm (restrictPair D.toSeqDom (C.toTorus (R.sites X)) P.Ub P.J) ∈ R.domain X

/-- **The terms are defined at the restrictions of the pairs of the constructions of the scales `m ≥ j + D_j`** (`lem:collected-terms`(ii), by
`prop:deep-membership`). -/
theorem RTermFamily.IsBounded.restrict_mem (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L) (hρ : ρ.IsValid N C.L)
    {R : RTermFamily N (C.pi j hj)} {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid C.size} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 r ϱ κ) (hdef : R.IsDefinedOnDeep D Q ρ 𝓡) {Dj m : ℕ} (hD : IsDeepRadii D.toSeqDom ρ r₀ r₁ c Dj j) (h𝓡 : IsRootClass Q ρ 𝓡 𝓒)
    (h𝓡₀ : AreDeepRoots 𝓡 𝓡₀ Dj j) (hm : j + Dj ≤ m) {Y : Finset (Site C.size)} {q : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus Y)}
    (hq : q ∈ pairsOver (S := D.toSeqDom) (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁) (C.toTorus Y)) :
    (pairOnEquiv (D.ef_preimage_toTorus Y)).symm q ∈ R.fullPairs Y := by
  intro X hX hs
  obtain ⟨U, w, hw, P, F, hF, hq1, hq2, -, -⟩ := hq
  have h1 := hdef X hX (P.restrict j P.Ω (C.toTorus (R.sites X))) F
    (hF.restrict_formedSet (Y := C.toTorus (R.sites X)) hComplex hL hρ hD h𝓡 h𝓡₀ (Scales.toTorus_mono hs) le_rfl hm)
    (hF.mem.interior.restrict hF.mem.separated.anti (by rw [hF.mem.scale]; omega) (by rw [hF.mem.set]; exact Scales.toTorus_mono hs))
    ⟨hF.mem.separated.zero, fun i (hi : i < j) => hF.mem.separated.sep i (by rw [hF.mem.scale]; omega)⟩ rfl rfl
  have h2 : (((pairOnEquiv (D.ef_preimage_toTorus Y)).symm (gaugePair D.toSeqDom w q)).restrict hs).EqInner
      ((pairOnEquiv (D.ef_preimage_toTorus (R.sites X))).symm (restrictPair D.toSeqDom (C.toTorus (R.sites X)) P.Ub P.J)) :=
    ⟨funext fun b => congrFun hq1 (bondsInEquivOfEq (D.ef_preimage_toTorus Y) ⟨b.1, bondsIn_mono hs b.2⟩),
      fun b hb => hq2 (bondsInEquivOfEq (D.ef_preimage_toTorus Y) ⟨b.1, bondsIn_mono hs b.2⟩)
        (isInteriorBond_fineSet_cast (D.ef_preimage_toTorus Y) (innerBondsIn_mono hs hb))⟩
  have h3 := (hR.interior_local X (mem_domains.2 hX) _ _ h2).1.2 h1
  rw [pairOnEquiv_symm_gaugePair (D.ef_preimage_toTorus Y) w q, PairOn.restrict_gauge] at h3
  have h4 := hR.gauge_mem X (mem_domains.2 hX) _ h3 (fun x => (w (x.cast D.size_eq_N0))⁻¹) fun x => G.carrier.inv_mem (hw _)
  rw [PairOn.gauge_gauge] at h4
  have e : ((fun x => (w (x.cast D.size_eq_N0))⁻¹) * fun x => w (x.cast D.size_eq_N0) : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1 :=
    funext fun x => inv_mul_cancel _
  rw [e, PairOn.gauge_one] at h4
  exact h4

/-! ### The sum over the scales -/

/-- The scales `j ≥ 1` whose terms are collected at the scale `m`: `m_j = j + D_j = m`. -/
abbrev CollectIdx (Dp : ℕ → ℕ) (m : ℕ) : Type := {j // j ∈ (range m).filter fun j => 1 ≤ j ∧ j + Dp j = m}

theorem CollectIdx.spec {Dp : ℕ → ℕ} {m : ℕ} (i : CollectIdx Dp m) : i.1 < m ∧ 1 ≤ i.1 ∧ i.1 + Dp i.1 = m := by
  have h := mem_filter.1 i.2
  exact ⟨mem_range.1 h.1, h.2⟩

/-- **The sum of the collected families** of the scales `j` with `m_j = m` (`eq:collected-step`), at every scale `m`. -/
def collectedFamilies (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (Dp : ℕ → ℕ) (m : ℕ) (hm : m ≤ C.k) : RegularFamily N (C.pi m hm) (C.cells m hm) :=
  RegularFamily.sum fun i : CollectIdx Dp m => (Rf i.1 (i.spec.1.le.trans hm)).collectedInto i.spec.2.2 hm

/-- The constant of the collected family of the scale `j` (`eq:collected-bound`). -/
def collectedConst (C : CubeSystem) (κ : ℝ) (Dp : ℕ → ℕ) (ϱ : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * Dp j) * ϱ j

/-- **The hypotheses of `thm:collected-step` on the families `𝐑^{(j)}` (here `Rf j`)** which are collected at the scale `m`: they are families of `𝐑`-terms with the
bounds `ϱ_j`, defined on the sets `𝔈_j(X^{∼w}; θρ)`, the depths satisfy `eq:collection-depth`, and the sums of the collected families are covariant
(`lem:collected-terms`(iii)). -/
structure AreCollected (Q : PairSetting hG D.toSeqDom) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root D.toSeqDom N))
    (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (Dp : ℕ → ℕ) (ϱ : ℕ → ℝ) (κ : ℝ) (m : ℕ) (hm : m ≤ C.k) : Prop where
  bounded : ∀ j hj, 1 ≤ j → j + Dp j = m → ∃ 𝔘 r, (Rf j hj).IsBounded G 𝔘 r (ϱ j) κ ∧ r.side ∣ (C.pi m hm).side
  nonneg : ∀ j, 0 ≤ ϱ j
  two_le : ∀ j, 1 ≤ j → j + Dp j = m → 2 ≤ Dp j
  deep : ∀ j hj, 1 ≤ j → j + Dp j = m → (Rf j hj).IsDefinedOnDeep D Q ρ 𝓡
  radii : ∀ j, 1 ≤ j → j + Dp j = m → IsDeepRadii D.toSeqDom ρ r₀ r₁ c (Dp j) j
  roots : ∀ j, 1 ≤ j → j + Dp j = m → AreDeepRoots 𝓡 𝓡₀ (Dp j) j
  sum_covariant : ∀ j hj (h : j + Dp j = m), 1 ≤ j →
    ((Rf j hj).collectedInto h hm).SumCovariant hG hm Q.P.aV0 fun Xh => (Rf j hj).fullPairs ((C.pi m hm).unionSites Xh)

/-- **The sum of the collected families is a family of terms on the pairs of the constructions** at the scale `n + 1`, on the torus of the sequence of
domains, with the rate `(23/20)κ`. -/
def collectedTermsOn (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L) (hρ : ρ.IsValid N C.L) {κ : ℝ}
    (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) (h𝓡 : IsRootClass Q ρ 𝓡 𝓒) {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {Dp : ℕ → ℕ} {ϱ : ℕ → ℝ} {n : ℕ} (hn : n + 1 ≤ C.k) (h : AreCollected D Q ρ r₀ r₁ c 𝓡 𝓡₀ Rf Dp ϱ κ (n + 1) hn) :
    TermsOn Q (n + 1) (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ (n + 1) α₀ α₁) (∑ i : CollectIdx Dp (n + 1), collectedConst C κ Dp ϱ i.1) (23 / 20 * κ) :=
  termsOnOfRegularAlong D hn (collectedFamilies Rf Dp)
    (𝔒' := fun Xh => {p | ∀ i : CollectIdx Dp (n + 1), p.1 ∈ (Rf i.1 (i.spec.1.le.trans hn)).fullPairs ((C.pi (n + 1) hn).unionSites Xh)})
    (RegularFamily.IsRegularAlong.sum fun i => by
      obtain ⟨𝔘, r, hb, hr⟩ := h.bounded i.1 (i.spec.1.le.trans hn) i.spec.2.1 i.spec.2.2
      exact hb.collectedInto_isRegularAlong hL (h.nonneg _) hκ (h.two_le _ i.spec.2.1 i.spec.2.2) i.spec.2.2 hn hr fun Xh q hq => hq.elim fun _ hU => hU i)
    (RegularFamily.sumCovariant_sum fun i => (h.sum_covariant i.1 (i.spec.1.le.trans hn) i.spec.2.2 i.spec.2.1).mono fun Xh q hq => hq.elim fun _ hU => hU i)
    fun F q U V hqU _ i => by
      have hq : q ∈ pairsOver (S := D.toSeqDom) (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ (n + 1) α₀ α₁) (C.toTorus ((C.pi (n + 1) hn).unionSites F)) := ⟨U, hqU⟩
      obtain ⟨𝔘, r, hb, -⟩ := h.bounded i.1 (i.spec.1.le.trans hn) i.spec.2.1 i.spec.2.2
      exact hb.restrict_mem D hComplex hL hρ (h.deep _ _ i.spec.2.1 i.spec.2.2) (h.radii _ i.spec.2.1 i.spec.2.2) h𝓡
        (h.roots _ i.spec.2.1 i.spec.2.2) i.spec.2.2.le hq

/-- If the terms of the families `𝐑^{(j)}` are real at the real pairs, then so are those of the sum of the collected families, at the pairs of the
constructions (`thm:collected-step`(iii)). -/
theorem collectedTermsOn_im (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L) (hρ : ρ.IsValid N C.L) {κ : ℝ}
    (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) (h𝓡 : IsRootClass Q ρ 𝓡 𝓒) {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {Dp : ℕ → ℕ} {ϱ : ℕ → ℝ} {n : ℕ} (hn : n + 1 ≤ C.k) (h : AreCollected D Q ρ r₀ r₁ c 𝓡 𝓡₀ Rf Dp ϱ κ (n + 1) hn)
    (hR : ∀ i : CollectIdx Dp (n + 1), (Rf i.1 (i.spec.1.le.trans hn)).IsRealOnReal G) {X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hX : IsLocDomain D.toSeqDom (n + 1) X) {z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hz : z ∈ D.toSeqDom.TL (n + 1) ∩ X)
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X} (hq : q ∈ pairsOver (S := D.toSeqDom) (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ (n + 1) α₀ α₁) X)
    (h1 : ∀ b, q.1 b ∈ G.carrier) (h2 : ∀ b, q.2 b ∈ G.lie) :
    ((collectedTermsOn (α₀ := α₀) (α₁ := α₁) D hComplex hL hρ hκ h𝓡 hn h).E X q z).im = 0 := by
  obtain ⟨F, hF, rfl, a, ha, rfl⟩ := exists_domain_point hn hX hz
  have e : (collectedTermsOn (α₀ := α₀) (α₁ := α₁) D hComplex hL hρ hκ h𝓡 hn h).E = regularTermFamily D (collectedFamilies Rf Dp) (n + 1) := rfl
  rw [e, regularTermFamily_apply D hn _ hF rfl (D.ef_preimage_toTorus _) q a rfl]
  show (∑ i : CollectIdx Dp (n + 1), (Rf i.1 (i.spec.1.le.trans hn)).collectedInto i.spec.2.2 hn F
    ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hn).unionSites F))).symm q) a).im = 0
  rw [Complex.im_sum]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨𝔘, r, hb, -⟩ := h.bounded i.1 (i.spec.1.le.trans hn) i.spec.2.1 i.spec.2.2
  exact RTermFamily.collectedInto_im (hR i) i.spec.2.2 hn F (hb.restrict_mem D hComplex hL hρ (h.deep _ _ i.spec.2.1 i.spec.2.2)
    (h.radii _ i.spec.2.1 i.spec.2.2) h𝓡 (h.roots _ i.spec.2.1 i.spec.2.2) i.spec.2.2.le hq) (fun b => ⟨h1 _, h2 _⟩) a

/-- **The sum of the collected families on the torus is continuous in a parameter** at the real pairs of the constructions, if the terms of the families
`𝐑^{(j)}` are continuous at every real pair at which they are defined. -/
theorem collectedFamilies_continuous (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L) (hρ : ρ.IsValid N C.L) {κ : ℝ}
    (h𝓡 : IsRootClass Q ρ 𝓡 𝓒) {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {Dp : ℕ → ℕ} {ϱ : ℕ → ℝ} {n : ℕ} (hn : n + 1 ≤ C.k) (h : AreCollected D Q ρ r₀ r₁ c 𝓡 𝓡₀ Rf Dp ϱ κ (n + 1) hn)
    {Pm : Type*} [TopologicalSpace Pm] {f : Pm → ∀ j (hj : j ≤ C.k) X, PairOn N ((Rf j hj).sites X) → ℂ}
    (hf : ∀ j hj X, ∀ q ∈ (Rf j hj).domain X, q.IsReal G → Continuous fun t => f t j hj X q) {X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    (hX : IsLocDomain D.toSeqDom (n + 1) X) {z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hz : z ∈ D.toSeqDom.TL (n + 1) ∩ X)
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom X} (hq : q ∈ pairsOver (S := D.toSeqDom) (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ (n + 1) α₀ α₁) X)
    (h1 : ∀ b, q.1 b ∈ G.carrier) (h2 : ∀ b, q.2 b ∈ G.lie) :
    Continuous fun t => regularTermFamily D (collectedFamilies (fun j hj => (Rf j hj).withFun (f t j hj)) Dp) (n + 1) X q z := by
  obtain ⟨F, hF, rfl, a, ha, rfl⟩ := exists_domain_point hn hX hz
  have e : ∀ t, regularTermFamily D (collectedFamilies (fun j hj => (Rf j hj).withFun (f t j hj)) Dp) (n + 1) _ q (C.emb ((C.cells (n + 1) hn).centre a)) =
      ∑ i : CollectIdx Dp (n + 1), ((Rf i.1 (i.spec.1.le.trans hn)).withFun (f t i.1 (i.spec.1.le.trans hn))).collectedInto i.spec.2.2 hn F
        ((pairOnEquiv (D.ef_preimage_toTorus ((C.pi (n + 1) hn).unionSites F))).symm q) a := fun t =>
    regularTermFamily_apply D hn _ hF rfl (D.ef_preimage_toTorus _) q a rfl
  refine (continuous_finsetSum _ fun i _ => ?_).congr fun t => (e t).symm
  obtain ⟨𝔘, r, hb, -⟩ := h.bounded i.1 (i.spec.1.le.trans hn) i.spec.2.1 i.spec.2.2
  exact RTermFamily.collectedInto_continuous (hf _ _) i.spec.2.2 hn F (hb.restrict_mem D hComplex hL hρ (h.deep _ _ i.spec.2.1 i.spec.2.2)
    (h.radii _ i.spec.2.1 i.spec.2.2) h𝓡 (h.roots _ i.spec.2.1 i.spec.2.2) i.spec.2.2.le hq) (fun b => ⟨h1 _, h2 _⟩) a

end Deep

end CoreLean.WilsonLoop
