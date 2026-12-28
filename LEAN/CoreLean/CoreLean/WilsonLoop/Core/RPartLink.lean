module

public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Core.LabelBoundaryTerm
public import CoreLean.WilsonLoop.Core.RTermsLink
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

@[expose] public section

/-!
# The `𝐑`-part of the action of a term as a sum of terms of finer scales

`prop:inner-exponent` (Core, `BALABAN_CORE.tex`), the part `Σ_τ (f_τ(U_n(A)) - f_τ(U_{n+1}))` of the exponent of the terms of the operation: for the
`𝐑`-terms of a density it is the difference of the `𝐑`-parts `eq:effective-action`(c), and each of its terms satisfies the hypotheses of
`prop:r-potentials`.

* `RTermFamily.castGrid`: a family on a lattice of the same size, written differently; `castGrid_spec`, `IsBounded.castGrid`: its terms and its
  properties.
* `TermAction.rFam`, `TermAction.rIdx`: the families and the pairs `(j, X)` of the terms of the `𝐑`-part, on the lattice of the sequence of the step.
* `TermAction.rPart_sub_eq`: the identity.
* `TermAction.rFam_finerTerm`: the hypotheses `FinerTerm` for the terms of a density.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField Cubes Blocks

variable {N : ℕ}

/-- A grid is determined by the side of its cubes. -/
theorem CubeGrid.eq_of_side {n : ℕ} [NeZero n] {g g' : CubeGrid n} (h : g'.side = g.side) : g' = g := by
  have hp := g.side_pos
  obtain ⟨s, m, ho, hs⟩ := g
  obtain ⟨s', m', ho', hs'⟩ := g'
  obtain rfl : s' = s := h
  obtain rfl : m' = m := Nat.eq_of_mul_eq_mul_left hp (hs'.trans hs.symm)
  rfl

/-- The current of a transported configuration, as a form. -/
theorem form1_cast_current {n n' : ℕ} [NeZero n] [NeZero n'] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (e : n = n') (U : Config N n) :
    Form1.cast e (current a hG U) = current a hG (U.cast e) := by
  subst e
  rfl

namespace RTermFamily

variable {n n' : ℕ} [NeZero n] [NeZero n'] {π : CubeGrid n} {G : GaugeGroup N}

/-- A family of `𝐑`-terms on a lattice whose size is written differently. -/
def castGrid (R : RTermFamily N π) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) : RTermFamily N π' := by
  subst e
  exact (CubeGrid.eq_of_side hs).symm ▸ R

/-- **The terms of the transported family** at transported pairs: the domain, the value, and the linear size. The set `X'` is the set `X` of
cubes, which is read off the sites. -/
theorem castGrid_spec (R : RTermFamily N π) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X : Finset π.Idx} {X' : Finset π'.Idx}
    (hX : ∀ x : Site n, π'.cubeOf (x.cast e) ∈ X' ↔ π.cubeOf x ∈ X) :
    (∀ (U : Config N n) (J : Form1 N n), (pairRestrict ((R.castGrid e π' hs).sites X') (U.cast e, Form1.cast e J) ∈ (R.castGrid e π' hs).domain X' ↔
        pairRestrict (R.sites X) (U, J) ∈ R.domain X) ∧
      R.castGrid e π' hs X' (pairRestrict ((R.castGrid e π' hs).sites X') (U.cast e, Form1.cast e J)) = R X (pairRestrict (R.sites X) (U, J))) ∧
      π'.linSize X' = π.linSize X ∧ (X' ∈ domains π'.num ↔ X ∈ domains π.num) := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl : X' = X := by
    ext c
    obtain ⟨x, rfl⟩ : ∃ x, π'.cubeOf x = c := ⟨π'.centre c, π'.cubeOf_centre c⟩
    exact hX x
  exact ⟨fun U J => ⟨Iff.rfl, rfl⟩, rfl, Iff.rfl⟩

/-- **The properties of the transported family.** -/
theorem IsBounded.castGrid {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid n} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 r ϱ κ) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) :
    ∃ (𝔘' : (X : Finset π'.Idx) → Set (PairOn N ((R.castGrid e π' hs).sites X))) (r' : CubeGrid n'),
      (R.castGrid e π' hs).IsBounded G 𝔘' r' ϱ κ := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  exact ⟨𝔘, r, hR⟩

end RTermFamily

/-! ### The terms of the `𝐑`-part -/

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) {n : ℕ} (ℓ : Label C n) {R₀ : ℕ} [NeZero R₀]
  (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k)

/-- The family of `𝐑`-terms of the scale `j` on the lattice of the sequence of the step. -/
def rFam (i : FinerIdx hn) : RTermFamily N (FinerIdx.grid hn i.1) :=
  (T.R i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).castGrid D.size_eq_N0 (FinerIdx.grid hn i.1) rfl

/-- **The pairs `(j, X)` of the `𝐑`-part**: `1 ≤ j ≤ n`, and `X ∈ 𝐃_j` lies in `Λ_j^{∼-1}` and is not collected. -/
def rIdx : Finset (FinerIdx hn) :=
  Finset.univ.sigma fun j : Fin (n + 1) => (domains (C.pi j ((Nat.lt_succ_iff.1 j.2).trans hn)).num).filter fun X =>
    1 ≤ (j : ℕ) ∧ (C.pi j ((Nat.lt_succ_iff.1 j.2).trans hn)).unionSites X ⊆ ℓ.innerΛ j ((Nat.lt_succ_iff.1 j.2).trans hn) ∧
      X ∉ T.collected j ((Nat.lt_succ_iff.1 j.2).trans hn)

theorem mem_rIdx {i : FinerIdx hn} : i ∈ T.rIdx ℓ D hn ↔ IsConn i.2 ∧ 1 ≤ (i.1 : ℕ) ∧
    (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).unionSites i.2 ⊆ ℓ.innerΛ i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn) ∧
      i.2 ∉ T.collected i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn) := by
  exact Finset.mem_sigma.trans ⟨fun h => ⟨mem_domains.1 (Finset.mem_filter.1 h.2).1, (Finset.mem_filter.1 h.2).2⟩,
    fun h => ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_domains.2 h.1, h.2⟩⟩⟩

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The value of a term of the transported family at the pair of a transported configuration with its current. -/
theorem rFam_onPairs (a : ℂ) (i : FinerIdx hn) (U : Config N C.size) :
    (T.rFam D hn i).onPairs i.2 (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0)) =
      T.R i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn) i.2 (PairOn.ofCurrent a hG _ U) := by
  rw [← form1_cast_current a hG D.size_eq_N0 U]
  exact ((RTermFamily.castGrid_spec (T.R i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)) D.size_eq_N0 (FinerIdx.grid hn i.1) rfl (X := i.2) (X' := i.2)
    fun x => iff_of_eq (congrArg (· ∈ i.2) (cubeOf_stepGrid D ((Nat.lt_succ_iff.1 i.1.2).trans hn) x))).1 U (current a hG U)).2

/-- **The `𝐑`-part of the exponent**: the difference of the `𝐑`-parts at two configurations is the sum of the differences of the terms `(j, X)`. -/
theorem rPart_sub_eq (a : ℂ) (U V : Config N C.size) :
    T.rPart ℓ a hG U - T.rPart ℓ a hG V = ∑ i ∈ T.rIdx ℓ D hn,
      ((T.rFam D hn i).onPairs i.2 (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0)) -
        (T.rFam D hn i).onPairs i.2 (V.cast D.size_eq_N0, current a hG (V.cast D.size_eq_N0))) := by
  simp only [rFam_onPairs, rIdx]
  rw [Finset.sum_sigma, Fin.sum_univ_succ, Finset.sum_eq_zero, zero_add]
  · unfold rPart
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr (Finset.ext fun X => ?_) fun X _ => sub_sub_sub_cancel_right _ _ _
    have h1 : X ∈ T.rDomains ℓ j ↔ X ∈ domains (C.pi (j + 1) (ℓ.succ_le_k j)).num ∧
        (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j) ∧ X ∉ T.collected (j + 1) (ℓ.succ_le_k j) := by
      simp only [rDomains, Finset.mem_filter]
    have h2 := T.mem_rIdx ℓ D hn (i := ⟨j.succ, X⟩)
    exact h1.trans ⟨fun h => (Finset.mem_sigma.1 (h2.2 ⟨mem_domains.1 h.1, Nat.succ_le_succ (Nat.zero_le _), h.2⟩)).2, fun h =>
      have h3 := h2.1 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, h⟩)
      ⟨mem_domains.2 h3.1, h3.2.2⟩⟩
  · intro X hX
    exact absurd (Finset.mem_filter.1 hX).2.1 (by simp)

/-- The properties of the terms of the transported families, at a pair `(j, X)` of the `𝐑`-part. -/
theorem rFam_isBounded {κ : ℝ} {ϱ : ℕ → ℝ} {𝔘 : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) → Set (PairOn N ((T.R j hj).sites X))}
    {r : (j : ℕ) → j ≤ C.k → CubeGrid C.size} (hR : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (T.R j hj).IsBounded G (𝔘 j hj) (r j hj) (ϱ j) κ)
    {i : FinerIdx hn} (hi : i ∈ T.rIdx ℓ D hn) : i.2 ∈ domains (FinerIdx.grid hn i.1).num ∧
      ∃ 𝔘' r', (T.rFam D hn i).IsBounded G 𝔘' r' (ϱ i.1) κ := by
  obtain ⟨hX, h1, -⟩ := (T.mem_rIdx ℓ D hn).1 hi
  exact ⟨mem_domains.2 hX, (hR i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn) h1 (Nat.lt_succ_iff.1 i.1.2)).castGrid D.size_eq_N0 (FinerIdx.grid hn i.1) rfl⟩

/-- **An `𝐑`-term of a density satisfies the hypotheses of `prop:r-potentials`** at the background `U` of the step, if its domain contains the
pairs of the constructions and its set satisfies (a) and (b) there. -/
theorem rFam_finerTerm [NeZero N] {Q : PairSetting hG D.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D.toSeqDom N)}
    {Pb : PairData D.toSeqDom N} {Ωb : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} {m : MoveNums} {κ : ℝ} {ϱ : ℕ → ℝ}
    {𝔘 : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) → Set (PairOn N ((T.R j hj).sites X))}
    {r : (j : ℕ) → j ≤ C.k → CubeGrid C.size} (hR : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (T.R j hj).IsBounded G (𝔘 j hj) (r j hj) (ϱ j) κ)
    {i : FinerIdx hn} (hi : i ∈ T.rIdx ℓ D hn) (h : RTermRead Q ρ 𝓡 Pb n i.1 Ωb i.dom U m.ts)
    (hcont : ∀ (P : PairData D.toSeqDom N) (F : BaseForms N D.toSeqDom), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = i.1 → P.Ω = Ωb → P.X = i.dom →
      (P.Ub, P.J) ∈ (T.rFam D hn i).pairSet i.2)
    (h0 : ∀ l, 0 < ρ.ρ₀ l) (hc : 0 < ρ.c) (hw : (i.1 : ℕ) < n → (ρ.trivWeights D.toSeqDom.L i.1).Le N m.Λ)
    {k' : ℕ} (h𝓡 : trivialRoot D.toSeqDom N k' ∈ 𝓡) (hk' : n ≤ k')
    (hint : ∀ x ∈ fineSet D.toSeqDom i.dom, D.toSeqDom.ef x ∈ D.toSeqDom.Ω n)
    (hgauge : (i.1 : ℕ) < n → ∀ q : (stepGrid D.toSeqDom hn).Idx,
      (∃ x ∈ fineSet D.toSeqDom i.dom, (stepGrid D.toSeqDom hn).cubeOf x ∈ octant q) →
        ∃ v A, GaugeOn G D.toSeqDom (WalkFamilies.gset D.toSeqDom n (octant q)) n m.tA U v A)
    (hcurrent : (i.1 : ℕ) < n → ∀ μ x, IsInteriorBond D.toSeqDom (fineSet D.toSeqDom i.dom) μ x →
      sp D.toSeqDom.L D.toSeqDom.k n ^ 3 * ‖current (PairConcrete.aC D.toSeqDom) hG U μ x‖ ≤ m.tJ) :
    FinerTerm hG U Q.βd m i ((T.rFam D hn i).pairSet i.2) ((T.rFam D hn i).onPairs i.2) (ϱ i.1 * Real.exp (-(κ * i.size))) := by
  obtain ⟨hX, 𝔘', r', hR'⟩ := T.rFam_isBounded ℓ D hn hR hi
  rw [← neg_mul]
  exact RTermFamily.IsBounded.finerTerm hR' hX ((T.mem_rIdx ℓ D hn).1 hi).2.1 h hcont h0 hc hw h𝓡 hk' hint hgauge hcurrent

/-- **An `𝐑`-term of a density in several layers**: its family of moves at the background (`cor:layer-r-potentials`), if its domain contains the pairs
of the constructions. -/
theorem rFam_fieldFam [NeZero N] {Q : PairSetting hG D.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D.toSeqDom N)}
    {Pb : PairData D.toSeqDom N} {Ωb : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} {ts κ : ℝ} {ϱ : ℕ → ℝ}
    {𝔘 : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) → Set (PairOn N ((T.R j hj).sites X))}
    {r : (j : ℕ) → j ≤ C.k → CubeGrid C.size} (hR : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (T.R j hj).IsBounded G (𝔘 j hj) (r j hj) (ϱ j) κ)
    {i : FinerIdx hn} (hi : i ∈ T.rIdx ℓ D hn) (h : RTermRead Q ρ 𝓡 Pb n i.1 Ωb i.dom U ts)
    (hcont : ∀ (P : PairData D.toSeqDom N) (F : BaseForms N D.toSeqDom), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F) → P.j = i.1 → P.Ω = Ωb → P.X = i.dom →
      (P.Ub, P.J) ∈ (T.rFam D hn i).pairSet i.2) :
    FieldFam hG D.toSeqDom i.dom n Q.βd U ts ((T.rFam D hn i).pairSet i.2) ((T.rFam D hn i).onPairs i.2)
      (ϱ i.1 * Real.exp (-(κ * i.size))) := by
  obtain ⟨hX, 𝔘', r', hR'⟩ := T.rFam_isBounded ℓ D hn hR hi
  rw [← neg_mul]
  exact hR'.fieldFam hX h hcont

end TermAction

end CoreLean.WilsonLoop

end
