module

public import CoreLean.WilsonLoop.Core.AssignedTermBorel
public import CoreLean.WilsonLoop.Core.AssignedTermNear
public import CoreLean.WilsonLoop.Core.SmallCouplings

/-!
# The assigned component of the operation

Core, `cor:assigned-terms`, `prop:r-local-terms`(ii), (iii), `cor:left-behind-pairs`.
This is the collection step. It takes the domains of the individual readings on the
support prescribed by the corollary, their properties there and their estimates.
The action and the lumped terms are unchanged.
-/

@[expose] public section

open Finset Real
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StepFrame

open CoreTerm DensityTerm.ComponentForm HistoryTests Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ι β : Type*}

/-- **Collection of the assigned functions** (Core, `cor:assigned-terms`).
`D` is the ambient domain and `E i` is the domain of the reading of summand `i`.
The boundary properties of the individual readings are used on the common domain
only where their share is nonzero. The domain conditions are separate from the
estimate on the polydisc and the count of the old terms. -/
theorem assemble_assignedRest
    (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (ν : LumpedNumbers)
    {t : FormedTerm C G n} (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4))
    {ρ : t.1.label.RChoice} (𝒯 : OperationTerms t (op n) ρ) (hn : n ≤ Φ.D₀.toSeqDom.k)
    (D : AssignedDomain t (op n) ρ) (E : ι × β → AssignedDomain t (op n) ρ)
    (I : Finset ι) (K : Finset β) (u : ι × β → AssignedIndex (C.pi n t.1.label.ord_le).num)
    (v : ι × β → (assignedTemplate D).AssignedValue)
    (hR : 180 ≤ C.R n) {a k k₁ d H : ℝ} (hk : 0 ≤ k + 3) (ha : 0 ≤ a)
    (h₁ : 420 * (k + 3) + 2 * a ≤ k₁ - 1) (ha' : 3 * 2 ^ 9 * exp (-a) ≤ 1)
    (σ : β → ℕ → Finset (C.pi n t.1.label.ord_le).Idx) (q : ι × β → ℕ)
    (hinj : Set.InjOn (fun j ↦ (σ j 0, σ j 1, σ j 2)) ↑K)
    (hv : ∀ Y ∈ restDomains ρ, ∀ F p, ∀ z ∈ (assignedTemplate (assignedCommon (I ×ˢ K) u D E)).domain Y F p,
      let g := C.pi n t.1.label.ord_le
      let X := fun X : ρ.treated ↦ X.val
      let J := t.1.label.pieceSources ρ.treated
      ∃ (B : ι → Finset g.Idx) (M kT : ι → ℝ), (∀ i ∈ I, 0 ≤ M i) ∧
        (∀ i ∈ I, k + kappaC + 4 ≤ kT i) ∧
        (∑ i ∈ I with B i ⊆ Y, M i * exp (-(kappaC * g.linSize (B i))) ≤
          H * exp (2 * g.linSize Y)) ∧
        ∀ i ∈ I, ∀ j ∈ K, (∀ l, ¬(u (i, j)).original X ⊆ assignedBodies ρ l) →
          assignedWeights ρ u (i, j) Y ≠ 0 → v (i, j) Y z.1 F p z.2.1 z.2.2 ≠ 0 →
          (u (i, j)).CanLink X J (C.R n) ∧
          (u (i, j)).CountsAt g X J Y (B i) (σ j) (q (i, j)) ∧
          ((∀ l < 3, σ j l = ∅) → d ≤ g.linSize (B i)) ∧
          ‖v (i, j) Y z.1 F p z.2.1 z.2.2‖ ≤
            M i * exp (-(kT i) * g.linSize (B i)) * exp (-(k₁ - 1) * q (i, j))) :
    let L := operationLabel hL t ρ
    let Ω := L.rotationLayers n t.1.label.ord_le
    let S := (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds
    let adm := fun Y ↦ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)
    let W := assignedWeights ρ u
    let A := assignedActive ρ (I ×ˢ K) u
    let B := assignedTemplate (assignedCommon (I ×ˢ K) u D E)
    let J := assignedOutside ρ (I ×ˢ K) u
    let f : ι × β → B.AssignedValue := fun i Y q F p g h ↦
      (u i).signedValue (v i Y q F p g h)
    let V := fun i ↦ { B with toFun := f i }
    let pairs := fun Y ↦ Φ.Sp.layerPairsIn n L.Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i)
      (fun i ↦ Φ.c.fR * Φ.c.α₁ i) L.support (B.support Y)
    let moved := fun (D' : AssignedDomain t (op n) ρ) Y ↦
      Φ.ContainsMovedPairs hn L (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n))
        (restGeometry ρ) (assignedTemplate D') Y (restRegions ρ Y) (7 / 8)
    (∀ x V', Φ.IsOperationPoint hL op ν t r ρ x V' → ∀ Y ∈ restDomains ρ,
      let U := Φ.operationBackground hL t ρ x V'
      let z := (PairOn.ofCurrent (C.spacing 0) Φ.c.hG (B.support Y) U.toConfig,
        (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1))
      let p := operationPending t (op n) ρ x V'
      z ∈ D Y (t.1.fluct x) p ∧ ∀ i ∈ A Y, z ∈ E i Y (t.1.fluct x) p) →
    (∀ Y ∈ restDomains ρ, ∀ F p, ∀ z ∈ D Y F p, z.2.1 ∈ adm Y) →
    (assignedTemplate D).HasOpenDomains G (restDomains ρ) Ω (Φ.radii (7 / 8))
      (restGeometry ρ) S adm →
    (∀ i, (assignedTemplate (E i)).HasOpenDomains G {Y ∈ restDomains ρ | i ∈ A Y}
      Ω (Φ.radii (7 / 8)) (restGeometry ρ) S adm) →
    (∀ Y ∈ restDomains ρ, moved D Y ∧ ∀ i ∈ A Y, moved (E i) Y) →
    B.IsBoundaryShape G (restDomains ρ) pairs Ω (Φ.radii (7 / 8)) (restGeometry ρ) S adm →
    B.ReadsOn (restDomains ρ) L.support →
    (∀ i ∈ J, let R : Set (Finset (C.pi n t.1.label.ord_le).Idx) :=
      {Y | Y ∈ restDomains ρ ∧ W i Y ≠ 0}
      (V i).IsBoundaryShape G R pairs Ω (Φ.radii (7 / 8)) (restGeometry ρ) S adm ∧
      (V i).ReadsOn R L.support ∧
      (V i).ReadsRotatedFields G R (fun Y ↦ (restRegions ρ Y).biUnion C.relicAnchors) ∧
      (∀ Y, W i Y ≠ 0 → (V i).IsRealAt G Y) ∧ ∀ Y ∈ R, (V i).IsSeedBorel G Y) →
    let T := { 𝒯 with rest := assignedBoundary ρ B (I ×ˢ K) u v }
    Φ.AssignedRest hL op ν r T hn (H * (exp (-d) + exp (-a * (C.R n - 1 : ℕ))) * exp 1) k ∧
      ∀ Y ∈ restDomains ρ, T.rest.IsSeedBorel G Y := by
  intro L Ω S adm W A B J f V pairs moved hm had hD hE hmov hB hread hs T
  refine ⟨⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x U hx Y hY
    exact (mem_assignedCommon (I ×ˢ K) u (D := D) (E := E)).2 (hm x U hx Y hY)
  · exact assignedBoundary_isBounded B I K u v hB (fun i hi ↦ (hs i hi).1) hR hk ha h₁ ha'
      σ q hinj hv
  · exact fun Y hY F p z hz ↦ had Y hY F p z hz.1
  · exact assignedCommon_open (I ×ˢ K) u hD hE
  · exact BoundaryFamily.isRealOnReal_assignedFamily (B := B) (I := J) (v := f) W
      fun i hi ↦ (hs i hi).2.2.2.1
  · exact hread.assignedFamily (I := J) (v := f) W fun i hi ↦ (hs i hi).2.1
  · exact BoundaryFamily.readsRotatedFields_assignedFamily (B := B) (I := J) (v := f) W
      fun i hi ↦ (hs i hi).2.2.1
  · exact fun Y hY ↦ assignedCommon_defined Φ hL (I ×ˢ K) u (hmov Y hY).1 (hmov Y hY).2
  · exact fun Y hY ↦ BoundaryFamily.isSeedBorel_assignedFamily (B := B) (I := J) (v := f) W
      fun i hi hw ↦ (hs i hi).2.2.2.2 Y ⟨hY, hw⟩


section Smallness

open Filter

/-- The numerical cost of the three powersets for the choice of `a` in the
proof of `cor:assigned-terms`(iii). -/
theorem assigned_triple_rate {κ : ℝ} (hk : 8 ≤ κ) :
    3 * 2 ^ 9 * exp (-((184 * κ - 1261) / 2)) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
  have he : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  calc
    _ ≤ (2 : ℝ) ^ 11 := by norm_num
    _ ≤ exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) he _
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith

/-- **Smallness of the prefactor** (Core, `cor:assigned-terms`(iii)). For
`d = R_n - 8` and `a ≥ 1` both reserves absorb a fixed power of the inverse
coupling and of its logarithm. The threshold is uniform in the order and in the
admissible system. -/
theorem exists_gamma_assigned {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (b p : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < 1 ∧ ∀ {D : ThresholdData} {s : StepNumbers} {C : CubeSystem},
      D.γ ≤ γ₀ → s.IsAdmissible D C → ∀ n ≤ C.k, 180 ≤ C.R n ∧
        ∀ H a : ℝ, 1 ≤ a → H ≤ A * logInv (s.ĝ n) ^ p * exp (b * logInv (s.ĝ n)) →
          H * (exp (-((C.R n : ℝ) - 8)) + exp (-a * (C.R n - 1 : ℕ))) * exp 1 ≤ ε := by
  have ht := CubeGrid.eventually_assigned_small zero_lt_one hε p b
    (2 * A * exp 9) (by positivity)
  obtain ⟨γ₀, hγ, hγ', hsmall⟩ := exists_gamma_of_eventually
    ((eventually_ge_atTop (180 : ℝ)).and ht)
  refine ⟨γ₀, hγ, hγ', ?_⟩
  intro D s C hD hs n hn
  obtain ⟨hx, h⟩ := hsmall _ (hs.ĝ_pos n hn) ((hs.ĝ_le n hn).trans hD)
  let x := logInv (s.ĝ n)
  have hx' : 1 ≤ x := le_trans (by norm_num) hx
  have hr : x ^ 2 ≤ (C.R n : ℝ) := by
    rw [← Real.rpow_two, show C.R n = C.L ^ C.eR n from rfl, Nat.cast_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hx' D.two_le_r).trans (hs.R_least n hn).1
  have hR : 180 ≤ C.R n := by
    have hh : (180 : ℝ) ≤ x := hx
    have hh' : (180 : ℝ) ≤ C.R n :=
      le_trans (le_trans (by norm_num : (180 : ℝ) ≤ 180 ^ 2)
        (pow_le_pow_left₀ (by norm_num) hh 2)) hr
    exact_mod_cast hh'
  refine ⟨hR, fun H a ha hH ↦ ?_⟩
  have he : exp (-a * (C.R n - 1 : ℕ)) ≤ exp (-((C.R n : ℝ) - 8)) := by
    rw [exp_le_exp, Nat.cast_sub (by omega : 1 ≤ C.R n), Nat.cast_one]
    have hr₁ : (1 : ℝ) ≤ C.R n := by exact_mod_cast (show 1 ≤ C.R n by omega)
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.2 hr₁)]
  have hx₀ := zero_le_one.trans hx'
  refine le_trans ?_ (h (C.R n) hr)
  have h₁ := mul_le_mul hH (add_le_add (le_refl (exp (-((C.R n : ℝ) - 8)))) he) (by positivity)
    (show 0 ≤ A * x ^ p * exp (b * x) by positivity)
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos 1).le).trans_eq ?_
  have heq : exp 9 * exp (b * x - 1 * C.R n) =
      exp (b * x) * exp (-((C.R n : ℝ) - 8)) * exp 1 := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  change A * x ^ p * exp (b * x) * _ * exp 1 =
    2 * A * exp 9 * x ^ p * exp (b * x - 1 * C.R n)
  rw [show 2 * A * exp 9 * x ^ p * exp (b * x - 1 * C.R n) =
      2 * A * x ^ p * (exp 9 * exp (b * x - 1 * C.R n)) by ring, heq]
  ring

end Smallness

end CoreLean.WilsonLoop.StepFrame

end
