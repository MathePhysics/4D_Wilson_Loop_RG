module

public import CoreLean.WilsonLoop.Core.ActionExtension
public import CoreLean.WilsonLoop.Core.NewBoundaryTerm

@[expose] public section

/-!
# The exponent of the new term

Core, the proof of `thm:step-density`, "The weight of the action", "The terms of the operation of the old scales", "The terms at scale `n + 1`", and "The
constant": the effective action of the old term at the new background, the term `c_{n+1} A(φ_{n+1}, U)`, and a sum over the polymers of the scale `n + 1` add up
to the effective action of the new term and a constant.

* `RegularFamily.add`: the sum of two families of regular terms.
* `TermAction.rPart_extend_succ`: the `𝐑`-part of the new action.
* `TermAction.eval_extend`: the new action in terms of the old one.
* `TermAction.eval_add_polymers_eq`: the exponent, with the boundary terms `eq:new-boundary-term` and the collected boundary terms.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} {C : CubeSystem} {P : Type*} {n : ℕ}

/-- The sum of two families of regular terms. -/
def RegularFamily.add {m : ℕ} [NeZero m] {π c : CubeGrid m} (E E' : RegularFamily N π c) : RegularFamily N π c :=
  ⟨fun X q z => E X q z + E' X q z⟩

theorem RegularFamily.sumIn_add {m : ℕ} [NeZero m] {π c : CubeGrid m} {G : GaugeGroup N} (E E' : RegularFamily N π c) (a : ℂ) (hG : G.LieInput)
    (Λ : Finset (Site m)) (U : Config N m) (z : c.Idx) : (E.add E').sumIn a hG Λ U z = E.sumIn a hG Λ U z + E'.sumIn a hG Λ U z :=
  sum_add_distrib

/-- A collected boundary term vanishes at the domains in `Λ_m^{∼-1}`. -/
theorem RTermFamily.collectedBoundaryInto_eq_zero {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) {n' : ℕ} (ℓ : Label C n') {m D : ℕ} (h : j + D = m)
    (hm : m ≤ C.k) {Xh : Finset (C.pi m hm).Idx} (hX : (C.pi m hm).unionSites Xh ⊆ ℓ.innerΛ m hm) (q : PairOn N ((C.pi m hm).unionSites Xh)) :
    R.collectedBoundaryInto ℓ h hm Xh q = 0 := by
  subst h
  have h1 : R.collectedBoundary ℓ D hm Xh q = (ℓ.collectedWeight (j + D) hm Xh : ℂ) * _ := rfl
  exact h1.trans (by rw [ℓ.collectedWeight_eq_zero (j + D) hm hX, Complex.ofReal_zero, zero_mul])

namespace TermAction

variable (T : TermAction N C P) (D : DensityCouplings N C) {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
  (ρ : CollectionRadii) (φ : Site C.size → ℝ) (R : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
  (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) P) (e β βc : ℝ)
  (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

open Classical in
/-- **The `𝐑`-part of the new action**: the scales `j ≤ n`, and the new `𝐑`-terms of the domains in `Λ_{n+1}^{∼-1}`, none of which is collected. -/
theorem rPart_extend_succ (U : Config N C.size) :
    (T.extend (ℓ.step σ hLR) ρ φ R B e).rPart (ℓ.step σ hLR) a hG U =
      ∑ j : Fin n, (T.R (j + 1) (ℓ.succ_le_k j)).sumOver a hG ((T.extend (ℓ.step σ hLR) ρ φ R B e).rDomains (ℓ.step σ hLR) j.castSucc) U +
        (R hk).sumOver a hG ((domains (C.pi (n + 1) hk).num).filter fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk) U := by
  unfold rPart
  rw [Fin.sum_univ_castSucc]
  refine congrArg₂ (fun x y : ℂ => x + y) (sum_congr rfl fun j _ => ?_) ?_
  · have hne : (j : ℕ) + 1 ≠ n + 1 := by have := j.isLt; omega
    exact congrArg (fun f : RTermFamily N (C.pi (j + 1) (ℓ.succ_le_k j)) =>
      f.sumOver a hG ((T.extend (ℓ.step σ hLR) ρ φ R B e).rDomains (ℓ.step σ hLR) j.castSucc) U) (T.extend_R_of_ne (ℓ.step σ hLR) ρ φ R B e hne (ℓ.succ_le_k j))
  · have hd : (T.extend (ℓ.step σ hLR) ρ φ R B e).rDomains (ℓ.step σ hLR) (Fin.last n) =
        (domains (C.pi (n + 1) hk).num).filter fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk := by
      ext X
      constructor
      · intro hX
        obtain ⟨a1, a2, -⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨a1, a2⟩
      · intro hX
        obtain ⟨a1, a2⟩ := mem_filter.1 hX
        refine mem_filter.2 ⟨a1, a2, fun hc => Label.not_isCollected_of_lt (R := ρ) (j := n + 1) (hj := hk) (X := X) ?_ hc⟩
        have h2 := ρ.two_le_depth (C := C) (n + 1)
        change n + 1 < n + 1 + ρ.depth C (n + 1)
        omega
    exact (congrArg (fun f : RTermFamily N (C.pi (n + 1) hk) =>
      f.sumOver a hG ((T.extend (ℓ.step σ hLR) ρ φ R B e).rDomains (ℓ.step σ hLR) (Fin.last n)) U) (T.extend_R_self (ℓ.step σ hLR) ρ φ R B e hk)).trans
        (congrArg (fun s => (R hk).sumOver a hG s U) hd)

open Classical in
/-- **The new action in terms of the old one**, at one configuration: with `c = g_n^{-2} − g_{n+1}^{-2} − β − β^c`, the old action and `c A(φ_{n+1}, U)`, the
regular part and the `𝐑`-part of the scale `n + 1`, and the new boundary terms add up to the new action, the parts collected at the scale `n + 1`, and the
difference of the constants. -/
theorem eval_extend (hcol : T.IsCollection ℓ ρ) (hsep : ℓ.IsNested) (hw : ∀ j : Fin n, (T.R (j + 1) (ℓ.succ_le_k j)).width ≤ 3) (U : Config N C.size)
    (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.eval D ℓ a hG U F p h + (((D.coupling n ^ 2)⁻¹ - (D.coupling (n + 1) ^ 2)⁻¹ - β - βc : ℝ) : ℂ) * weightedAction φ U +
        ((D.extend n β βc E Ec).regularAt a hG (n + 1) hk ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U +
          (R hk).sumOver a hG ((domains (C.pi (n + 1) hk).num).filter fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk) U +
            ∑ X ∈ (ℓ.step σ hLR).boundaryDomains (Fin.last n), B hk X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)) =
      (T.extend (ℓ.step σ hLR) ρ φ R B e).eval (D.extend n β βc E Ec) (ℓ.step σ hLR) a hG U F p h +
        (∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then (T.R (j + 1) (ℓ.succ_le_k j)).collectedAt a hG h' hk (ℓ.step σ hLR) U else 0) +
          ((e : ℂ) - T.const) := by
  have h1 := T.weight_extend σ hLR ρ φ R B e β βc D.coupling U
  have h2 := T.regularPart_extend D σ hLR ρ φ R B e β βc E Ec a hG U
  have h3 := T.rPart_extend σ hLR ρ φ R B e a hG hcol hsep hw U
  have h4 := T.rPart_extend_succ σ hLR ρ φ R B e a hG U
  have h5 := T.boundaryPart_extend σ hLR ρ φ R B e a hG U F p h
  have h6 : (T.extend (ℓ.step σ hLR) ρ φ R B e).eval (D.extend n β βc E Ec) (ℓ.step σ hLR) a hG U F p h =
      -weightedAction (invCouplingSq D.coupling (T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (n + 1)) U +
        (T.extend (ℓ.step σ hLR) ρ φ R B e).regularPart (D.extend n β βc E Ec) (ℓ.step σ hLR) a hG U +
          (T.extend (ℓ.step σ hLR) ρ φ R B e).rPart (ℓ.step σ hLR) a hG U + (T.extend (ℓ.step σ hLR) ρ φ R B e).boundaryPart (ℓ.step σ hLR) a hG U F p h - e := rfl
  rw [h6, h2, h4, h5, eval]
  linear_combination h1 + h3

open Classical in
/-- **The exponent of the new term** (Core, the proof of `thm:step-density`): let the regular terms `𝐄^{(n+1)}_c` be the sum of a family `𝐄_g` and of the
collected families of the scales `j` with `m_j = n + 1`, and the boundary terms the sum of `eq:new-boundary-term` for the numbers `P(X)` and of the collected
boundary terms. If the terms `eq:new-boundary-term` vanish at the domains which do not meet `Ω_{n+1}` and `Z_{n+1}^∼`, the old action, `c_{n+1} A(φ_{n+1}, U)`,
and `∑_X P(X)` add up to the new action and a constant. -/
theorem eval_add_polymers_eq (hcol : T.IsCollection ℓ ρ) (hsep : ℓ.IsNested) (hw : ∀ j : Fin n, (T.R (j + 1) (ℓ.succ_le_k j)).width ≤ 3) (U : Config N C.size)
    (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) (Eg : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk))
    (hEc : ∀ V, V = U ∨ V = 1 → ∀ X ∈ domains (C.pi (n + 1) hk).num, (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).Λ (n + 1) → ∀ z,
      Ec hk X (PairOn.ofCurrent a hG _ V) z = Eg X (PairOn.ofCurrent a hG _ V) z + ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
        (T.R (j + 1) (ℓ.succ_le_k j)).collectedInto h' hk X (PairOn.ofCurrent a hG _ V) z else 0)
    (Pt : Finset (C.pi (n + 1) hk).Idx → ℂ)
    (hB : ∀ X ∈ (ℓ.step σ hLR).boundaryDomains (Fin.last n), (B hk X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)) =
      newBoundaryTerm Pt ((E hk).add Eg) (R hk) a hG ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U X +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
          (T.R (j + 1) (ℓ.succ_le_k j)).collectedBoundaryInto (ℓ.step σ hLR) h' hk X (PairOn.ofCurrent a hG _ U) else 0)
    (hv : ∀ X ∈ domains (C.pi (n + 1) hk).num, X ∉ (ℓ.step σ hLR).boundaryDomains (Fin.last n) →
      newBoundaryTerm Pt ((E hk).add Eg) (R hk) a hG ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U X = 0) :
    T.eval D ℓ a hG U F p h + (((D.coupling n ^ 2)⁻¹ - (D.coupling (n + 1) ^ 2)⁻¹ - β - βc : ℝ) : ℂ) * weightedAction φ U +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, Pt X =
      (T.extend (ℓ.step σ hLR) ρ φ R B e).eval (D.extend n β βc E Ec) (ℓ.step σ hLR) a hG U F p h +
        ((e : ℂ) - T.const +
          (∑ z ∈ (C.cells (n + 1) hk).pointsIn ((ℓ.step σ hLR).innerΛ (n + 1) hk), ((E hk).add Eg).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) 1 z +
            ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk),
              R hk X (PairOn.ofCurrent a hG _ 1) -
            ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
              ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => ¬ Disjoint ((C.pi (n + 1) hk).unionSites X) ((ℓ.step σ hLR).Ω (n + 1))),
                (T.R (j + 1) (ℓ.succ_le_k j)).collectedBoundaryInto (ℓ.step σ hLR) h' hk X (PairOn.ofCurrent a hG _ 1) else 0)) := by
  -- the collected families and boundary terms of a scale
  set cf : Config N C.size → Fin n → ℂ := fun V j => if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
    ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((ℓ.step σ hLR).innerΛ (n + 1) hk),
      ((T.R (j + 1) (ℓ.succ_le_k j)).collectedInto h' hk).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) V z else 0 with hcf
  set cb : Config N C.size → Fin n → ℂ := fun V j => if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
    ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => ¬ Disjoint ((C.pi (n + 1) hk).unionSites X) ((ℓ.step σ hLR).Ω (n + 1))),
      (T.R (j + 1) (ℓ.succ_le_k j)).collectedBoundaryInto (ℓ.step σ hLR) h' hk X (PairOn.ofCurrent a hG _ V) else 0 with hcb
  have h0 := T.eval_extend D σ hLR ρ φ R B e β βc E Ec a hG hcol hsep hw U F p h
  -- the regular part
  have h1 : ∀ V, V = U ∨ V = 1 → ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((ℓ.step σ hLR).innerΛ (n + 1) hk), (Ec hk).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) V z =
      ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((ℓ.step σ hLR).innerΛ (n + 1) hk), Eg.sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) V z + ∑ j, cf V j := fun V hV => by
    have h2 : ∀ z, (Ec hk).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) V z = Eg.sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) V z +
        ∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
          ((T.R (j + 1) (ℓ.succ_le_k j)).collectedInto h' hk).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) V z else 0 := fun z => by
      unfold RegularFamily.sumIn
      rw [sum_congr rfl fun X hX => hEc V hV X (mem_filter.1 hX).1 (mem_filter.1 hX).2.2 z, sum_add_distrib, sum_comm]
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      split_ifs
      · rfl
      · exact sum_const_zero
    rw [sum_congr rfl fun z _ => h2 z, sum_add_distrib, sum_comm]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [hcf]
    dsimp only
    split_ifs
    · rfl
    · exact sum_const_zero
  have h3 : (D.extend n β βc E Ec).regularAt a hG (n + 1) hk ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U =
      ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((ℓ.step σ hLR).innerΛ (n + 1) hk), ((E hk).add Eg).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) U z + ∑ j, cf U j -
        (∑ z ∈ (C.cells (n + 1) hk).pointsIn ((ℓ.step σ hLR).innerΛ (n + 1) hk), ((E hk).add Eg).sumIn a hG ((ℓ.step σ hLR).Λ (n + 1)) 1 z + ∑ j, cf 1 j) := by
    unfold DensityCouplings.regularAt
    rw [D.extend_E_self β βc E Ec hk, D.extend_Ec_self β βc E Ec hk, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h1 U (Or.inl rfl), h1 1 (Or.inr rfl),
      sum_congr rfl fun z _ => (E hk).sumIn_add Eg a hG _ U z, sum_congr rfl fun z _ => (E hk).sumIn_add Eg a hG _ 1 z, sum_add_distrib, sum_add_distrib]
    ring
  -- the collected parts
  have h4 : (∑ j : Fin n, if h' : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then
      (T.R (j + 1) (ℓ.succ_le_k j)).collectedAt a hG h' hk (ℓ.step σ hLR) U else 0) = ∑ j, cf U j - ∑ j, cf 1 j + (∑ j, cb U j - ∑ j, cb 1 j) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hcf, hcb]
    dsimp only
    split_ifs
    · unfold RTermFamily.collectedAt
      rw [sum_sub_distrib, sum_sub_distrib]
    · ring
  -- the boundary terms
  have h5 : ∀ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => ¬ Disjoint ((C.pi (n + 1) hk).unionSites X) ((ℓ.step σ hLR).Ω (n + 1))),
      X ∉ (ℓ.step σ hLR).boundaryDomains (Fin.last n) → (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk := fun X hX hX' => by
    obtain ⟨a1, a2⟩ := mem_filter.1 hX
    refine (ℓ.step σ hLR).subset_innerΛ_of_disjoint ?_
    by_contra h6
    exact hX' (mem_filter.2 ⟨a1, a2, h6⟩)
  have h6 : (ℓ.step σ hLR).boundaryDomains (Fin.last n) ⊆
      (domains (C.pi (n + 1) hk).num).filter (fun X => ¬ Disjoint ((C.pi (n + 1) hk).unionSites X) ((ℓ.step σ hLR).Ω (n + 1))) := fun X hX => by
    obtain ⟨a1, a2, -⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨a1, a2⟩
  have h7 : ∑ X ∈ (ℓ.step σ hLR).boundaryDomains (Fin.last n), (B hk X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)) =
      ∑ X ∈ domains (C.pi (n + 1) hk).num,
        newBoundaryTerm Pt ((E hk).add Eg) (R hk) a hG ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U X + ∑ j, cb U j := by
    rw [sum_congr rfl hB, sum_add_distrib, sum_subset (h6.trans (filter_subset _ _)) hv, sum_comm]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [hcb]
    dsimp only
    split_ifs with h'
    · exact sum_subset h6 fun X hX hX' => (T.R (j + 1) (ℓ.succ_le_k j)).collectedBoundaryInto_eq_zero (ℓ.step σ hLR) h' hk (h5 X hX hX') _
    · exact sum_const_zero
  have h8 := sum_eq_add_newBoundaryTerm Pt ((E hk).add Eg) (R hk) a hG ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U
  have h9 : (R hk).sumOver a hG ((domains (C.pi (n + 1) hk).num).filter fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk) U =
      ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk), R hk X (PairOn.ofCurrent a hG _ U) -
        ∑ X ∈ (domains (C.pi (n + 1) hk).num).filter (fun X => (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk), R hk X (PairOn.ofCurrent a hG _ 1) :=
    sum_sub_distrib ..
  rw [h3, h4, h7, h9] at h0
  rw [h8]
  linear_combination h0

end TermAction

end CoreLean.WilsonLoop

end
