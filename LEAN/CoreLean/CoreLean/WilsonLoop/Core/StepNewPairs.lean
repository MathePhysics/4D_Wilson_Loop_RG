module

public import CoreLean.WilsonLoop.Core.StepArgCast
public import CoreLean.WilsonLoop.Core.NewBoundaryParts

@[expose] public section

/-!
# The pairs of the new boundary term

Core, `eq:new-boundary-term`: from the numbers `P(X)` the new regular terms and the new `𝐑`-term of `X` are subtracted, and the collected boundary terms are added. The new boundary
term is defined at the pairs at which these terms and `P(X)` are.

* `newTermPairs`: the pairs at which the subtracted and the collected `𝐑`-terms are defined; `termPairSet_newTermPairs`: the set is open, invariant under the gauge transformations with
  values in `G`, and reads the pairs in the support. The pairs of the arguments of a step lie in the spaces of the regular terms (`exists_restrict_mem_pairSpace`), which are not open, and
  are therefore not part of the set.
* `HasPart.newBoundary_castArgs`: the new boundary term as a part over the lattice of the density, for a part of `P(X)` over the lattice of the step.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Pairs

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)}

/-- A set of pairs under a condition which does not depend on the pair. -/
theorem TermPairSet.imp {p : Prop} {𝒬 : Set (PairOn N Y)} (h : p → TermPairSet G W 𝒬) : TermPairSet G W {q : PairOn N Y | p → q ∈ 𝒬} := by
  by_cases hp : p
  · have e : {q : PairOn N Y | p → q ∈ 𝒬} = 𝒬 := Set.ext fun q => ⟨fun h => h hp, fun h _ => h⟩
    rw [e]
    exact h hp
  · have e : {q : PairOn N Y | p → q ∈ 𝒬} = Set.univ := Set.eq_univ_of_forall fun q h => absurd h hp
    rw [e]
    exact TermPairSet.univ

end Pairs

variable {N j : ℕ} {G : GaugeGroup N} {P : Type*} {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- **The pairs of the new boundary term** of `X`: those whose restrictions belong to the sets of the subtracted `𝐑`-term and of the older `𝐑`-terms which are collected into `X`. -/
def newTermPairs {Λi : Finset (Site C.size)} (R : RTermFamily N (C.pi (n + 1) hk)) {n' : ℕ} (ℓ : Label C n') (D : ℕ → ℕ)
    (Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))) (X : Finset (C.pi (n + 1) hk).Idx) (Y : Finset (Site C.size)) : Set (PairOn N Y) :=
  ({q | ∀ hRY : R.sites X ⊆ Y, (C.pi (n + 1) hk).unionSites X ⊆ Λi → q.restrict hRY ∈ R.domain X} ∩
      ⋂ i : Fin n, ⋂ X' : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx, {q | ∀ hY : (Ro i).sites X' ⊆ Y, ((i : ℕ) + 1) + D (i + 1) = n + 1 ∧
        X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num ∧
        (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ ℓ.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) ∧
        (Ro i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → q.restrict hY ∈ (Ro i).domain X'})

variable {Λ Λi : Finset (Site C.size)} {𝔘E : PairSets N (C.pi (n + 1) hk)} {R : RTermFamily N (C.pi (n + 1) hk)} {n' : ℕ} {ℓ : Label C n'} {D : ℕ → ℕ}
  {Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))} {X : Finset (C.pi (n + 1) hk).Idx} {Y W : Finset (Site C.size)}
  {𝔘R : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (R.sites X))} {ρR : CubeGrid C.size} {ϱ κR : ℝ}
  {𝔘o : (i : Fin n) → (X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx) → Set (PairOn N ((Ro i).sites X))} {ρo : Fin n → CubeGrid C.size}
  {ϱo : Fin n → ℝ} {κo : ℝ}

/-- **The set of the pairs of the new boundary term** is open, invariant, and local. -/
theorem termPairSet_newTermPairs (hX : X ∈ Cubes.domains (C.pi (n + 1) hk).num)
    (hR : R.IsBounded G 𝔘R ρR ϱ κR) (hRo : R.HasOpenDomains G) (hRW : (C.pi (n + 1) hk).unionSites X ⊆ Λi → R.sites X ⊆ W)
    (ho : ∀ i, (Ro i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hoo : ∀ i, (Ro i).HasOpenDomains G)
    (hoW : ∀ i : Fin n, ((i : ℕ) + 1) + D (i + 1) = n + 1 → ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ ℓ.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        (Ro i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → (Ro i).sites X' ⊆ W) :
    TermPairSet G W (newTermPairs (Λi := Λi) R ℓ D Ro X Y) := by
  have all : ∀ {p : Prop} {𝒬 : p → Set (PairOn N Y)}, (∀ h, TermPairSet G W (𝒬 h)) → TermPairSet G W {q : PairOn N Y | ∀ h : p, q ∈ 𝒬 h} := fun {p 𝒬} h => by
    have e : {q : PairOn N Y | ∀ h : p, q ∈ 𝒬 h} = ⋂ h, 𝒬 h := (Set.ext fun q => Set.mem_iInter.symm)
    rw [e]
    exact TermPairSet.iInter h
  refine ((all fun hRY => TermPairSet.imp fun hc => hR.termPairSet hRo hX hRY (hRW hc)).inter
    (TermPairSet.iInter fun i => TermPairSet.iInter fun X' => all (𝒬 := fun hY => {q | _ → q ∈ {q : PairOn N Y | q.restrict hY ∈ (Ro i).domain X'}})
      fun hY => TermPairSet.imp fun hc => ?_))
  exact (ho i).termPairSet (hoo i) hc.2.1 hY (hoW i hc.1 X' hc.2.1 hc.2.2.1 hc.2.2.2)

open Classical in
/-- **The new boundary term as a part over the lattice of the density**, for a part of the numbers `P(X)` over the lattice of the step. -/
theorem HasPart.newBoundary_castArgs {m : ℕ} [NeZero m] (e : C.size = m) {A : Finset (Site C.size)} {Y' W' A' : Finset (Site m)} (hY : Y' = Y.image (Site.cast e))
    (hW : W' = W.image (Site.cast e)) (hA : A' = A.image (Site.cast e)) {Rb : Fin j → Set (Fin 4 × Site C.size)} {Rb' : Fin j → Set (Fin 4 × Site m)}
    (hRb : ∀ i μ x, (μ, x.cast e) ∈ Rb' i ↔ (μ, x) ∈ Rb i) {𝒬 : Set (PairOn N Y)} {𝒜' : ScaleForms N m → P → Set (BdArgs N m j Y')} {Ω : Type*}
    {F : Ω → ScaleForms N C.size} {p : Ω → P} {free : Prop} {a : ℂ} {hG : G.LieInput} {U : Ω → Config N C.size} {h : Ω → Fin j → Form1 N C.size}
    {z : Ω → Finset (C.pi (n + 1) hk).Idx → ℂ} {bP : ℝ}
    (hP : HasPart G W' Rb' A' 𝒜' (fun ω l => Form1.cast e (F ω l)) p (fun ω => (PairOn.ofCurrent a hG Y' (Config.cast e (U ω)), 1, fun i => Form1.cast e (h ω i))) free
      (fun ω => z ω X) bP)
    (hXd : X ∈ Cubes.domains (C.pi (n + 1) hk).num) (hXY : (C.pi (n + 1) hk).unionSites X ⊆ Y) (hΛW : (C.pi (n + 1) hk).unionSites X ⊆ Λ → (C.pi (n + 1) hk).unionSites X ⊆ W)
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {E₀ κE : ℝ} (hE : E.IsReadRegular G 𝔘E E₀ κE) (hE₀ : 0 ≤ E₀)
    (hEm : (C.pi (n + 1) hk).unionSites X ⊆ Λ → ∀ F p (s : BdArgs N C.size j Y), BdArgs.cast e hY s ∈ 𝒜' F p → s.1.restrict hXY ∈ 𝔘E X)
    (hR : R.IsBounded G 𝔘R ρR ϱ κR) (hϱ : 0 ≤ ϱ) (hRW : (C.pi (n + 1) hk).unionSites X ⊆ Λi → R.sites X ⊆ W) (hRY : (C.pi (n + 1) hk).unionSites X ⊆ Λi → R.sites X ⊆ Y)
    (hRo : ∀ i, (Ro i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hϱo : ∀ i : Fin n, 0 ≤ ϱo i)
    (hoW : ∀ i : Fin n, ((i : ℕ) + 1) + D (i + 1) = n + 1 → ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ ℓ.innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        (Ro i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → (Ro i).sites X' ⊆ W)
    {bC : Fin n → ℝ} (hbC₀ : ∀ i, 0 ≤ bC i)
    (hbC : ∀ i : Fin n, ∀ hD : ((i : ℕ) + 1) + D (i + 1) = n + 1, IsCollectedBound C (Nat.succ_le_of_lt (i.2.trans hk)) hD hk X (ϱo i) κo (bC i)) :
    HasPart G W Rb A (castArgs e hY (newTermPairs (Λi := Λi) R ℓ D Ro X Y ∩ 𝒬) 𝒜') F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), 1, h ω)) free
      (fun ω => newBoundaryTerm (z ω) E R a hG Λ Λi (U ω) X +
        ∑ i : Fin n, if hD : ((i : ℕ) + 1) + D (i + 1) = n + 1 then (Ro i).collectedBoundaryInto ℓ hD hk X (PairOn.ofCurrent a hG ((C.pi (n + 1) hk).unionSites X) (U ω))
          else 0)
      (bP + #((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ Λi)) * (E₀ * Real.exp (-κE * (C.pi (n + 1) hk).linSize X)) +
        ϱ * Real.exp (-κR * (C.pi (n + 1) hk).linSize X) + ∑ i, bC i) := by
  have hP' := HasPart.of_castArgs (t := fun ω => ((PairOn.ofCurrent a hG Y (U ω), 1, h ω) : BdArgs N C.size j Y)) (𝒬 := newTermPairs (Λi := Λi) R ℓ D Ro X Y ∩ 𝒬)
    e hY hW hA hRb (by simp only [BdArgs.cast_ofCurrent]; exact hP)
  exact HasPart.newBoundary (Λ := Λ) (Λi := Λi) hP' hXd hXY hΛW hE hE₀ (fun hc F p t ht => hEm hc _ p t ht.2) hR hϱ hRW
    (fun hc => ⟨hRY hc, fun F p t ht => ht.1.1.1 (hRY hc) hc⟩) ℓ hRo hϱo hoW
    (fun i hD F p t ht X' h1 h2 h3 => Set.mem_iInter.1 (Set.mem_iInter.1 ht.1.1.2 i) X' (h3.trans hXY) ⟨hD, h1, h2, h3⟩) hbC₀ hbC

end CoreLean.WilsonLoop

end
