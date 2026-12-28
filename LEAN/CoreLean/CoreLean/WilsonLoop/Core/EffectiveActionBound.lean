module

public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# Bounds of the effective action of a term

The effective action `A_m = −A(g_m(·)⁻², U) + 𝐄_m(U) + 𝐑_m(U) + 𝐁_m(U, A) − E` of a term of a
density (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:density`; [WL]
`eq:effective-action`) is a finite sum: over the scales `1 ≤ j ≤ m`, the points and the domains of
the lattices of the finite torus.  Each of its summands is bounded at the backgrounds which lie in
the domains of the terms (Core, `def:density`(v)): the action of a gauge field
(`norm_weightedAction_le`), the regular terms (`def:regular-terms`(iii), `def:derived-terms`(iii)),
the `𝐑`-terms (`def:other-terms`(i)) and the boundary terms (`def:other-terms`(ii)) on their
domains.  So the effective action is bounded, uniformly in the background, the fluctuation fields,
the pending variables and the boundary fields (`TermAction.exists_norm_eval_le`).  The relic terms
are only bounded above at the real arguments of their domains (`def:other-terms`(iii)), and so is
the real part of their sum (`TermAction.exists_re_relicPart_le`).  These are the bounds of the proof
of `lem:step-term` ("The identity of the step": "It is bounded, the terms being bounded, the relic
terms bounded above, and the action of a configuration on the finite torus being bounded").

## Main statements

* `CoreLean.WilsonLoop.RegularFamily.NormLeOn`, `RTermFamily.NormLeOn`,
  `BoundaryFamily.NormLeOn`: the terms of a family are bounded by `b X` on their sets or domains;
  the families in the classes of the Core are, with `b X = E₀ e^{-κ d_j(X)}`
  (`IsRegular.normLeOn`, `IsRegularAlong.normLeOn`, `RTermFamily.IsBounded.normLeOn`,
  `BoundaryFamily.IsBounded.normLeOn`).
* `CoreLean.WilsonLoop.RegularFamily.norm_sumIn_le`: the sum `𝐄(Λ, U, z)` of a family of regular
  terms bounded on its sets is bounded by the sum of the bounds over the domains of the sum.
* `CoreLean.WilsonLoop.TermAction.norm_regularPart_le`, `TermAction.norm_rPart_le`,
  `TermAction.norm_boundaryPart_le`: explicit bounds of `𝐄_m`, `𝐑_m` and `𝐁_m` at a background in
  the domains of the terms, independent of the background.
* `CoreLean.WilsonLoop.TermAction.norm_eval_le`, `TermAction.exists_norm_eval_le`: the effective
  action is bounded at the gauge fields in the domains of the terms.
* `CoreLean.WilsonLoop.TermAction.re_relicPart_le`, `TermAction.exists_re_relicPart_le`: the real
  part of the sum of the relic terms is bounded above at the real arguments.

## Implementation notes

The bounds of the terms enter as functions `b j X` of the scale and the domain: the Core's are
`E₀ e^{-κ d_j(X)}`, `ϱ_j e^{-κ d_j(X)}` and `B₀ e^{-κ d_j(X)}` (the `normLeOn` lemmas of the
classes), but only the existence of a bound at each domain is used.

## References

* Core, `eq:density`, `def:density`(ii)–(v), `def:regular-terms`, `def:derived-terms`,
  `def:other-terms`, the proof of `lem:step-term`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Families of terms bounded on their sets -/

namespace RegularFamily

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N} {a : ℂ} {hG : G.LieInput}

/-- **The regular terms of `E` are bounded by `b X` on the sets `𝔘 X`**: at every domain
`X ∈ 𝐃_j`, every point `z ∈ T^{(j)} ∩ X` and every pair `q ∈ 𝔘 X`, `|𝐄(X, q, z)| ≤ b X`.  The
bound of the classes of regular terms is `b X = E₀ e^{-κ d_j(X)}` (`IsRegular.normLeOn`,
`IsRegularAlong.normLeOn`). -/
def NormLeOn (E : RegularFamily N π c) (𝔘 : PairSets N π) (b : Finset π.Idx → ℝ) : Prop :=
  ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X, ‖E X q z‖ ≤ b X

variable {E : RegularFamily N π c} {𝔘 𝔓 : PairSets N π} {b b' : Finset π.Idx → ℝ}

theorem NormLeOn.mono (h : E.NormLeOn 𝔘 b) (h𝔓 : ∀ X, 𝔓 X ⊆ 𝔘 X) (hb : ∀ X, b X ≤ b' X) :
    E.NormLeOn 𝔓 b' :=
  fun X hX z hz q hq ↦ (h X hX z hz q (h𝔓 X hq)).trans (hb X)

/-- A family of regular terms (Core, `def:regular-terms`(iii)) is bounded by `E₀ e^{-κ d_j(X)}`
on its sets. -/
theorem IsRegular.normLeOn {E₀ κ : ℝ} (h : E.IsRegular G 𝔘 E₀ κ) :
    E.NormLeOn 𝔘 fun X ↦ E₀ * Real.exp (-κ * π.linSize X) :=
  h.norm_le

/-- A family of regular terms on the pairs of the constructions (Core, `def:derived-terms`(iii))
is bounded by `E₀ e^{-κ d_j(X)}` on its sets. -/
theorem IsRegularAlong.normLeOn {𝔒 : PairSetsOver N π} {E₀ κ : ℝ}
    (h : E.IsRegularAlong G 𝔒 E₀ κ) :
    E.NormLeOn (overPairs 𝔒) fun X ↦ E₀ * Real.exp (-κ * π.linSize X) :=
  h.norm_le

/-- **The sum of a family of regular terms over the domains in `Λ` is bounded** (Core,
`eq:regular-sum`, `def:regular-terms`(iii)): if the terms are bounded by `b X` on the sets `𝔘 X`
and the pairs of `V` at the domains in `Λ` lie in these sets, then
`|𝐄(Λ, V, z)| ≤ ∑_{X ∈ 𝐃_j, z ∈ X ⊂ Λ} b X`. -/
theorem norm_sumIn_le (hE : E.NormLeOn 𝔘 b) {Λ : Finset (Site n)} {V : Config N n}
    (hV : ∀ X ∈ Cubes.domains π.num, π.unionSites X ⊆ Λ → PairOn.ofCurrent a hG _ V ∈ 𝔘 X)
    (z : c.Idx) :
    ‖E.sumIn a hG Λ V z‖ ≤
      ∑ X ∈ (Cubes.domains π.num).filter
        (fun X ↦ z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Λ), b X := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun X hX ↦ ?_)
  obtain ⟨hXd, hz, hXΛ⟩ := by simpa only [mem_filter] using hX
  exact hE X hXd z hz _ (hV X hXd hXΛ)

end RegularFamily

namespace RTermFamily

variable {n : ℕ} [NeZero n] {π : CubeGrid n}

/-- **The `𝐑`-terms of `R` are bounded by `b X` on their domains at the domains `X ∈ 𝒟`**.  The
bound of a family of `𝐑`-terms at the domains `X ∈ 𝐃_j` is `ϱ e^{-κ d_j(X)}`
(`IsBounded.normLeOn`). -/
def NormLeOn (R : RTermFamily N π) (𝒟 : Set (Finset π.Idx)) (b : Finset π.Idx → ℝ) : Prop :=
  ∀ X ∈ 𝒟, ∀ q ∈ R.domain X, ‖R X q‖ ≤ b X

variable {R : RTermFamily N π} {𝒟 𝒟' : Set (Finset π.Idx)} {b b' : Finset π.Idx → ℝ}

theorem NormLeOn.mono (h : R.NormLeOn 𝒟 b) (h𝒟 : 𝒟' ⊆ 𝒟) (hb : ∀ X, b X ≤ b' X) :
    R.NormLeOn 𝒟' b' :=
  fun X hX q hq ↦ (h X (h𝒟 hX) q hq).trans (hb X)

/-- A family of `𝐑`-terms (Core, `def:other-terms`(i)) is bounded by `ϱ e^{-κ d_j(X)}` on its
domains at the domains `X ∈ 𝐃_j`. -/
theorem IsBounded.normLeOn {G : GaugeGroup N} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))}
    {ρ : CubeGrid n} {ϱ κ : ℝ} (h : R.IsBounded G 𝔘 ρ ϱ κ) :
    R.NormLeOn ↑(Cubes.domains π.num) fun X ↦ ϱ * Real.exp (-κ * π.linSize X) :=
  h.norm_le

end RTermFamily

namespace BoundaryFamily

variable {n : ℕ} [NeZero n] {π : CubeGrid n} {j : ℕ} {P : Type*}

/-- **The boundary terms of `B` are bounded by `b X` on their domains at the domains `X ∈ 𝒟`**,
at all fluctuation fields and pending variables.  The bound of a family of boundary terms is
`B₀ e^{-κ d_j(X)}` (`IsBounded.normLeOn`). -/
def NormLeOn (B : BoundaryFamily N π j P) (𝒟 : Set (Finset π.Idx)) (b : Finset π.Idx → ℝ) :
    Prop :=
  ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ B.domain X F p, ‖B X t.1 F p t.2.1 t.2.2‖ ≤ b X

variable {B : BoundaryFamily N π j P} {𝒟 𝒟' : Set (Finset π.Idx)} {b b' : Finset π.Idx → ℝ}

theorem NormLeOn.mono (h : B.NormLeOn 𝒟 b) (h𝒟 : 𝒟' ⊆ 𝒟) (hb : ∀ X, b X ≤ b' X) :
    B.NormLeOn 𝒟' b' :=
  fun X hX F p t ht ↦ (h X (h𝒟 hX) F p t ht).trans (hb X)

/-- A family of boundary terms (Core, `def:other-terms`(ii)) is bounded by `B₀ e^{-κ d_j(X)}` on
its domains. -/
theorem IsBounded.normLeOn {G : GaugeGroup N} {𝔘 Ω ρ geo S adm} {B₀ κ : ℝ}
    (h : B.IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ) :
    B.NormLeOn 𝒟 fun X ↦ B₀ * Real.exp (-κ * π.linSize X) :=
  h.norm_le

end BoundaryFamily

/-! ### The parts of the effective action -/

namespace TermAction

variable {C : CubeSystem} {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {m : ℕ}
  {ℓ : Label C m} {G : GaugeGroup N} {a : ℂ} {hG : G.LieInput}

/-- The domains of the `𝐑`-part are the domains `X ∈ 𝐃_{j+1}` in `Λ_{j+1}^{∼-1}` which are not
collected. -/
theorem mem_rDomains {j : Fin m} {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} :
    X ∈ T.rDomains ℓ j ↔ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num ∧
      (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j) ∧
      X ∉ T.collected (j + 1) (ℓ.succ_le_k j) := by
  classical
  simp only [rDomains, mem_filter]

variable (T D ℓ) in
/-- **The bound of the regular part** `𝐄_m` at the bounds `bE j X` and `bEc j X` of the regular
terms of `𝐄^{(j)}` and `𝐄^{(j)}_c` on their sets (`norm_regularPart_le`):
`∑_j [∑_{z ∈ T^{(j)} ∩ Λ_j^{∼-1}} 2 ∑_{X ∈ 𝐃_j, z ∈ X ⊂ Λ_j} (bE j X + bEc j X)
  + 12 |β_j + β^c_j| ∑_x |φ_j(x)|]`. -/
def regularBound (bE bEc : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ) : ℝ :=
  ∑ j : Fin m,
    (∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
        2 * ∑ X ∈ (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter
          (fun X ↦ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
              ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) ∧
            (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1)),
          (bE j X + bEc j X) +
      |D.β (j + 1) + D.βc (j + 1)| * (12 * ∑ x, |T.cutoff (j + 1) x|))

/-- **The regular part is bounded at a background in the sets of the regular terms** (Core,
`def:density`(ii), (v); `def:regular-terms`(iii), `def:derived-terms`(iii)): if the terms of
`𝐄^{(j)}` and `𝐄^{(j)}_c` are bounded by `bE j X` and `bEc j X` on the sets `𝔘` and `𝔓`, and the
pairs of `U` and of `1` at the domains in `Λ_j` lie in these sets, then `|𝐄_m(U)|` is at most
`regularBound`, independently of the gauge field `U`. -/
theorem norm_regularPart_le {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    {bE bEc : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hE : ∀ j : Fin m, (D.E (j + 1) (ℓ.succ_le_k j)).NormLeOn (𝔘 (j + 1) (ℓ.succ_le_k j)) (bE j))
    (hEc : ∀ j : Fin m,
      (D.Ec (j + 1) (ℓ.succ_le_k j)).NormLeOn (𝔓 (j + 1) (ℓ.succ_le_k j)) (bEc j))
    {U : Config N C.size} (hU : U.IsGaugeField)
    (hmem : ∀ (j : Fin m), ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) → ∀ V ∈ ({U, 1} : Set _),
        PairOn.ofCurrent a hG _ V ∈ 𝔘 (j + 1) (ℓ.succ_le_k j) X ∧
          PairOn.ofCurrent a hG _ V ∈ 𝔓 (j + 1) (ℓ.succ_le_k j) X) :
    ‖T.regularPart D ℓ a hG U‖ ≤ T.regularBound D ℓ bE bEc := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sub_le _ _).trans ?_)
  refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)) ?_
  · have hs : ∀ V ∈ ({U, 1} : Set (Config N C.size)),
        ‖(D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) V z‖ +
          ‖(D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) V z‖ ≤
        ∑ X ∈ (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter
            (fun X ↦ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
                ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) ∧
              (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1)),
          (bE j X + bEc j X) := fun V hV ↦ by
      rw [sum_add_distrib]
      exact add_le_add
        (RegularFamily.norm_sumIn_le (hE j) (fun X hX hXΛ ↦ (hmem j X hX hXΛ V hV).1) z)
        (RegularFamily.norm_sumIn_le (hEc j) (fun X hX hXΛ ↦ (hmem j X hX hXΛ V hV).2) z)
    have hU' := hs U (by simp)
    have h1 := hs 1 (by simp)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
    linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_weightedAction_le _ hU) (abs_nonneg _)

/-- **The `𝐑`-part is bounded at a background in the domains of the `𝐑`-terms** (Core,
`def:density`(iii), (v); `def:other-terms`(i)): if the terms of `𝐑^{(j)}` at the domains of the
`𝐑`-part are bounded by `bR j X` on their domains, which contain the pairs of `U` and of `1`, then
`|𝐑_m(U)| ≤ ∑_j ∑_X 2 bR j X`. -/
theorem norm_rPart_le
    {bR : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hR : ∀ j : Fin m, (T.R (j + 1) (ℓ.succ_le_k j)).NormLeOn ↑(T.rDomains ℓ j) (bR j))
    {U : Config N C.size}
    (hmem : ∀ (j : Fin m), ∀ X ∈ T.rDomains ℓ j, ∀ V ∈ ({U, 1} : Set _),
      PairOn.ofCurrent a hG _ V ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X) :
    ‖T.rPart ℓ a hG U‖ ≤ ∑ j : Fin m, ∑ X ∈ T.rDomains ℓ j, 2 * bR j X := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun X hX ↦ (norm_sub_le _ _).trans ?_))
  linarith [hR j X hX _ (hmem j X hX U (by simp)), hR j X hX _ (hmem j X hX 1 (by simp))]

/-- **The boundary part is bounded at a background in the domains of the boundary terms** (Core,
`def:density`(iii), (v); `def:other-terms`(ii)): if the terms of `𝐁^{(j)}` at the domains of the
boundary part are bounded by `bB j X` on their domains, and these domains contain the arguments
`(U, 1, h)`, then `|𝐁_m(U, A)| ≤ ∑_j ∑_X bB j X`. -/
theorem norm_boundaryPart_le
    {bB : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hB : ∀ j : Fin m, (T.B (j + 1) (ℓ.succ_le_k j)).NormLeOn ↑(ℓ.boundaryDomains j) (bB j))
    {U : Config N C.size} {F : ScaleForms N C.size} {p : P} {h : ScaleForms N C.size}
    (hmem : ∀ (j : Fin m), ∀ X ∈ ℓ.boundaryDomains j,
      (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
        (T.B (j + 1) (ℓ.succ_le_k j)).domain X F p) :
    ‖T.boundaryPart ℓ a hG U F p h‖ ≤ ∑ j : Fin m, ∑ X ∈ ℓ.boundaryDomains j, bB j X :=
  (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun X hX ↦ hB j X hX F p _ (hmem j X hX)))

/-- **The effective action is bounded at a gauge field in the domains of the terms** (Core,
`eq:density`, `def:density`(v); the proof of `lem:step-term`, "the terms being bounded … and the
action of a configuration on the finite torus being bounded"): if the regular terms are bounded
by `bE` and `bEc` on the sets `𝔘` and `𝔓`, and the `𝐑`-terms and the boundary terms by `bR` and
`bB` on their domains, then at a gauge field `U`, fluctuation fields `F`, pending variables `p`
and boundary fields `h` at which the background lies in the domains of the terms
(`BackgroundIn`), `|A_m(U)|` is at most
`12 ∑_x |g_m(x)⁻²| + regularBound + ∑_j ∑_X 2 bR j X + ∑_j ∑_X bB j X + |E|`. -/
theorem norm_eval_le {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    {bE bEc bR bB : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hE : ∀ j : Fin m, (D.E (j + 1) (ℓ.succ_le_k j)).NormLeOn (𝔘 (j + 1) (ℓ.succ_le_k j)) (bE j))
    (hEc : ∀ j : Fin m,
      (D.Ec (j + 1) (ℓ.succ_le_k j)).NormLeOn (𝔓 (j + 1) (ℓ.succ_le_k j)) (bEc j))
    (hR : ∀ j : Fin m, (T.R (j + 1) (ℓ.succ_le_k j)).NormLeOn ↑(T.rDomains ℓ j) (bR j))
    (hB : ∀ j : Fin m, (T.B (j + 1) (ℓ.succ_le_k j)).NormLeOn ↑(ℓ.boundaryDomains j) (bB j))
    {U : Config N C.size} {F : ScaleForms N C.size} {p : P} {h : ScaleForms N C.size}
    (hU : U.IsGaugeField) (hb : T.BackgroundIn ℓ a hG 𝔘 𝔓 U F p h) :
    ‖T.eval D ℓ a hG U F p h‖ ≤
      12 * ∑ x, |invCouplingSq D.coupling T.cutoff m x| + T.regularBound D ℓ bE bEc +
        ∑ j : Fin m, ∑ X ∈ T.rDomains ℓ j, 2 * bR j X +
        ∑ j : Fin m, ∑ X ∈ ℓ.boundaryDomains j, bB j X + |T.const| :=
  (norm_sub_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add
        ((norm_add_le _ _).trans <| add_le_add
          ((norm_neg _).trans_le (norm_weightedAction_le _ hU))
          (norm_regularPart_le hE hEc hU hb.regular))
        (norm_rPart_le hR hb.rTerm))
      (norm_boundaryPart_le hB hb.boundary))
    ((Complex.norm_real _).trans (Real.norm_eq_abs _)).le

/-- **The effective action is bounded at the gauge fields in the domains of the terms**,
uniformly in the gauge field, the fluctuation fields, the pending variables and the boundary
fields (`norm_eval_le`). -/
theorem exists_norm_eval_le {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    {bE bEc bR bB : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hE : ∀ j : Fin m, (D.E (j + 1) (ℓ.succ_le_k j)).NormLeOn (𝔘 (j + 1) (ℓ.succ_le_k j)) (bE j))
    (hEc : ∀ j : Fin m,
      (D.Ec (j + 1) (ℓ.succ_le_k j)).NormLeOn (𝔓 (j + 1) (ℓ.succ_le_k j)) (bEc j))
    (hR : ∀ j : Fin m, (T.R (j + 1) (ℓ.succ_le_k j)).NormLeOn ↑(T.rDomains ℓ j) (bR j))
    (hB : ∀ j : Fin m, (T.B (j + 1) (ℓ.succ_le_k j)).NormLeOn ↑(ℓ.boundaryDomains j) (bB j)) :
    ∃ M, ∀ (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size),
      U.IsGaugeField → T.BackgroundIn ℓ a hG 𝔘 𝔓 U F p h → ‖T.eval D ℓ a hG U F p h‖ ≤ M :=
  ⟨_, fun _ _ _ _ hU hb ↦ norm_eval_le hE hEc hR hB hU hb⟩

/-- **The real part of the sum of the relic terms is bounded above at the real arguments** (Core,
`def:other-terms`(iii): a relic term is "real and bounded above at the real arguments of its
domain"): if the relic term of every relic region `r` has its real part at most `bRel r` at the
real arguments of its domain, and the domains contain the arguments `(U, 1, h)` at a gauge field
`U` with values in `G`, a real spacing, and fluctuation and boundary fields with values in `𝔤`,
then the real part of the relic part is at most `∑_r bRel r`. -/
theorem re_relicPart_le {F : ScaleForms N C.size} {p : P}
    {bRel : (r : ℕ × Finset (Site C.size)) → r ∈ ℓ.relics → ℝ}
    (hrel : ∀ r (hr : r ∈ ℓ.relics),
      ∀ t ∈ (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
          {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p,
        BoundaryFamily.IsRealArg G t.1 F t.2.1 t.2.2 →
        ((T.relic r (ℓ.relic_scale_le_k hr)).term {(T.relic r (ℓ.relic_scale_le_k hr)).cube}
          t.1 F p t.2.1 t.2.2).re ≤ bRel r hr)
    (ha : a.im = 0) {U : Config N C.size} (hU : LatticeKappa.IsGField G U)
    (hF : ∀ i μ x, F i μ x ∈ G.lie) {h : ScaleForms N C.size} (hh : ∀ i μ x, h i μ x ∈ G.lie)
    (hmem : ∀ r (hr : r ∈ ℓ.relics), (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
      (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
        {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p) :
    (T.relicPart ℓ a hG U F p h).re ≤ ∑ r ∈ ℓ.relics.attach, bRel r.1 r.2 := by
  simp only [relicPart, Complex.re_sum]
  exact sum_le_sum fun r _ ↦ hrel r.1 r.2 _ (hmem r.1 r.2)
    ⟨PairOn.isReal_ofCurrent hG ha hU, hF, fun _ ↦ G.carrier.one_mem, fun i ↦ hh (i + 1)⟩

/-- **The real part of the sum of the relic terms is bounded above** uniformly at the real
arguments in the domains (`re_relicPart_le`), when each relic term is bounded above at the real
arguments of its domain (Core, `def:other-terms`(iii); `BoundaryFamily.IsRelicTerm.bddAbove`). -/
theorem exists_re_relicPart_le
    (hrel : ∀ r (hr : r ∈ ℓ.relics), ∃ M : ℝ, ∀ F p,
      ∀ t ∈ (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
          {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p,
        BoundaryFamily.IsRealArg G t.1 F t.2.1 t.2.2 →
        ((T.relic r (ℓ.relic_scale_le_k hr)).term {(T.relic r (ℓ.relic_scale_le_k hr)).cube}
          t.1 F p t.2.1 t.2.2).re ≤ M)
    (ha : a.im = 0) :
    ∃ M, ∀ (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size),
      LatticeKappa.IsGField G U → (∀ i μ x, F i μ x ∈ G.lie) → (∀ i μ x, h i μ x ∈ G.lie) →
      (∀ r (hr : r ∈ ℓ.relics), (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
        (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
          {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p) →
      (T.relicPart ℓ a hG U F p h).re ≤ M := by
  choose M hM using hrel
  exact ⟨_, fun U F p h hU hF hh hmem ↦
    re_relicPart_le (fun r hr ↦ hM r hr F p) ha hU hF hh hmem⟩

end TermAction

end WilsonLoop

end CoreLean
