module

public import CoreLean.DetVanish
public import CoreLean.DetSum
public import CoreLean.GaussDet

@[expose] public section

/-!
# `lem:determinant-polymers`(iii): the logarithm of the Gaussian integral as a sum over polymers

At a quadruple admissible on the torus at which `Γ` maps the `𝔤`-valued functions on `S` to such functions and is
symmetric and positive definite on them for the pairing `⟨A, A'⟩ = Σ_b tr A(b)A'(b)` (`formB`, the elements of `𝔤`
being Hermitean), and at which the family is an expansion of an operator `L` with `L v = log(l/γ_r)v` for the
eigenvectors `v` of `Γ` there:

    log ∫ e^{-½⟨A, ΓA⟩} dA = (N_S/2) log(2π/γ_r) + Σ_X E^d(X),

the integral over the `𝔤`-valued functions on `S` in the coordinates of an orthonormal basis, `N_S = dim 𝔤 · #S`, and
the sum over the polymers `X` of `π_{n+1}` (`determinant_polymers_iii`). The proof is that of the core:
`∫ = (2π)^{N_S/2}(det Γ)^{-1/2}` (`gauss_coords`), `log det Γ = Tr L + N_S log γ_r` (`logdet_eq`), `Tr L = Σ_b l_b(1, …, 1)`
(`trace_blocks`, `trace_restrC`, `lb_one`), `Σ_b l_b(1, …, 1) = -2Σ_X E^d(X)` (`sum_lb_one`), and `E^d(X) = 0` unless
`X` is a polymer (`Ed_eq_zero`).
-/

open Finset MeasureTheory Module
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
include hG in
/-- The diagonal entries of an operator expanded by a family which maps `𝔤^c`-valued data to `𝔤^c`-valued data
preserve `𝔤^c`. -/
lemma entryAt_lieC_of_exp {I : Type} {K : I → Quad S N → E →L[ℂ] E} {Φ : Quad S N} {Lop : E →L[ℂ] E}
    (hexp : IsWalkExpansion K Φ Lop) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) : ∀ X ∈ G.lieC, entryAt Lop b X ∈ G.lieC := fun X hX => by
  have hf : ∀ c, Pi.single (M := fun _ => Mat) b X c ∈ G.lieC := fun c => by
    by_cases hc : c = b
    · subst hc; rw [Pi.single_eq_same]; exact hX
    · rw [Pi.single_eq_of_ne hc]; exact G.lie_subset_lieC G.zero_mem_lie
  have hclosed : IsClosed ((G.lieCSubmodule hG : Set Mat)) := Submodule.isClosed_of_finiteDimensional _
  have hs := (hexp (Pi.single (M := fun _ => Mat) b X)).mapL
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.LBond S => Mat) b)
  rw [entryAt_apply, ← GaugeGroup.mem_lieCSubmodule hG]
  refine hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun u => ?_)
  refine (G.lieCSubmodule hG).sum_mem fun ι _ => ?_
  rw [GaugeGroup.mem_lieCSubmodule hG]
  exact hKlie ι Φ _ hf b

/-- The determinant of an operator which is symmetric and positive definite for a symmetric positive definite form
is positive. -/
lemma det_pos_of_form {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (T : V →ₗ[ℝ] V) (hT : ∀ u v, B (T u) v = B u (T v)) (hTpos : ∀ v, v ≠ 0 → 0 < B (T v) v) :
    0 < LinearMap.det T := by
  obtain ⟨k, e, l, he, hB⟩ := SRSpec.exists_eigenbasis_of_form B hsymm hpos T hT
  have hl : ∀ i, 0 < l i := fun i => by
    have h := hTpos (e i) (e.ne_zero i)
    rw [he i, map_smul, LinearMap.smul_apply, smul_eq_mul, hB i i] at h
    simpa using h
  have hTm : LinearMap.toMatrix e e T = Matrix.diagonal l := by
    ext i j
    rw [LinearMap.toMatrix_apply, he j, map_smul, e.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [← LinearMap.det_toMatrix e, hTm, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hl i

include hG in
/-- **`lem:determinant-polymers`(iii).** -/
theorem determinant_polymers_iii (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S))
    {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 Set.univ Φ)
    -- the operator `Γ`, symmetric and positive definite on the `𝔤`-valued functions on `S`
    (Γ : E →L[ℂ] E) (hΓV : ∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)),
      Γ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)))
    (hΓs : ∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), ∀ ν ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)),
      formB (Γ μ) ν = formB μ (Γ ν))
    (hΓp : ∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), μ ≠ 0 → 0 < formB (Γ μ) μ)
    -- the expansion of `log(Γ/γ_r)`
    {γr : ℝ} (hγ : 0 < γr) (Lop : E →L[ℂ] E) (hexp : IsWalkExpansion K Φ Lop)
    (hLV : ∀ μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), Lop μ ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)))
    (hLe : ∀ v ∈ realOn hG (Sset : Set (SequenceIndex.LBond S)), ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
      Lop v = ((Real.log (l / γr) : ℝ) : ℂ) • v)
    -- an orthonormal basis of the `𝔤`-valued functions on `S`
    {d : ℕ} (e : Module.Basis (Fin d) ℝ (realOn hG (Sset : Set (SequenceIndex.LBond S))))
    (he1 : ∀ i, formB (e i : E) (e i : E) = 1) (he0 : ∀ i j, i ≠ j → formB (e i : E) (e j : E) = 0) :
    d = finrank ℝ (VR hG) * Sset.card ∧
    ((Real.log (∫ x : EuclideanSpace ℝ (Fin d),
        Real.exp (-(formB ((∑ i, x i • e i : realOn hG (Sset : Set (SequenceIndex.LBond S))) : E)
          (Γ ((∑ i, x i • e i : realOn hG (Sset : Set (SequenceIndex.LBond S))) : E))) / 2)) : ℝ) : ℂ) =
      ((((finrank ℝ (VR hG) * Sset.card : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / γr) : ℝ) : ℂ) +
        ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset.filter
          (fun X => IsPolymerC (S := S) (piSide (S := S) m n) X), Ed hG hmn ω K Sset X Φ := by
  set B := formBL (realOn hG (Sset : Set (SequenceIndex.LBond S)))
  set T := restrictReal (realOn hG (Sset : Set (SequenceIndex.LBond S))) Γ hΓV
  set A := restrictReal (realOn hG (Sset : Set (SequenceIndex.LBond S))) Lop hLV
  have hBv : ∀ u v : (realOn hG (Sset : Set (SequenceIndex.LBond S))), B u v = formB (u : E) (v : E) := fun _ _ => rfl
  have hsymm : ∀ u v : (realOn hG (Sset : Set (SequenceIndex.LBond S))), B u v = B v u := fun u v => formB_symm _ _
  have hpos : ∀ v : (realOn hG (Sset : Set (SequenceIndex.LBond S))), v ≠ 0 → 0 < B v v := fun v hv =>
    formB_self_pos fun h => hv (Subtype.ext h)
  have hT : ∀ u v : (realOn hG (Sset : Set (SequenceIndex.LBond S))), B (T u) v = B u (T v) := fun u v => hΓs _ u.2 _ v.2
  have hTpos : ∀ v : (realOn hG (Sset : Set (SequenceIndex.LBond S))), v ≠ 0 → 0 < B (T v) v := fun v hv => hΓp _ v.2 fun h => hv (Subtype.ext h)
  -- the dimension
  have hdV : finrank ℝ (realOn hG (Sset : Set (SequenceIndex.LBond S))) = d := (finrank_eq_card_basis e).trans (Fintype.card_fin d)
  have hdim : d = finrank ℝ (VR hG) * Sset.card := by
    rw [← hdV, (realOnEquiv hG Sset).finrank_eq, Module.finrank_pi_fintype]
    simp [mul_comm]
  refine ⟨hdim, ?_⟩
  -- the Gaussian integral
  have he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    rw [hBv]
    split_ifs with h
    · subst h; exact he1 i
    · exact he0 i j h
  have hint := GaussDet.gauss_coords B hsymm T hT hTpos e he
  have hdet := det_pos_of_form B hsymm hpos T hT hTpos
  -- the logarithm of the determinant
  have hA : ∀ v (l : ℝ), 0 < l → T v = l • v → A v = Real.log (l / γr) • v := fun v l hl hv => by
    apply Subtype.ext
    have hv' : Γ (v : E) = (l : ℂ) • (v : E) := by
      have := congrArg Subtype.val hv
      rw [Submodule.coe_smul, ← Complex.coe_smul] at this
      exact this
    show Lop (v : E) = ((Real.log (l / γr) • v : (realOn hG (Sset : Set (SequenceIndex.LBond S)))) : E)
    rw [hLe _ v.2 l hl hv', Submodule.coe_smul, Complex.coe_smul]
  have hlog := GaussDet.logdet_eq B hsymm hpos T hT hTpos hγ A hA
  -- the trace as the sum of the `l_b(1, …, 1)`
  have htr : ((LinearMap.trace ℝ (realOn hG (Sset : Set (SequenceIndex.LBond S))) A : ℝ) : ℂ) =
      ∑ b ∈ Sset, lb hG hmn ω K b (extP hmn b (restrP Finset.univ fun _ => 1)) Φ := by
    rw [trace_blocks hG Lop hLV, Complex.ofReal_sum, ← Finset.sum_coe_sort Sset]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lb_one hG hmn hexp b (entryAt_lieC_of_exp hG hexp hKlie b),
      trace_restrC hG (entryAt Lop b) _ (entryAt_lie hG Lop hLV b.2)]
  have hsum := sum_lb_one hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM Sset hΦ
  -- the sets which are not polymers contribute nothing
  have hpoly : ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset, -2 * Ed hG hmn ω K Sset X Φ =
      -2 * ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset.filter
        (fun X => IsPolymerC (S := S) (piSide (S := S) m n) X), Ed hG hmn ω K Sset X Φ := by
    rw [← Finset.mul_sum, Finset.sum_filter_of_ne]
    intro X hX hne
    by_contra hnp
    refine hne (Ed_eq_zero hG hmn h4L hMw hn hsep hRM hK hδ hκ hδM Sset Set.univ (fun _ _ => Set.mem_univ _)
      (fun c hc => (Set.Finite.mem_toFinset _).1 (Finset.mem_powerset.1 hX hc)) (hΦ.mono (Set.subset_univ _))
      fun h => hnp h.1)
  -- assemble
  rw [show (fun x : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(formB ((∑ i, x i • e i : (realOn hG (Sset : Set (SequenceIndex.LBond S)))) : E) (Γ ((∑ i, x i • e i : (realOn hG (Sset : Set (SequenceIndex.LBond S)))) : E))) / 2)) =
      fun x => Real.exp (-(B (∑ i, x i • e i) (T (∑ i, x i • e i))) / 2) from rfl, hint]
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_div (Real.rpow_pos_of_pos h2π _).ne' (Real.sqrt_pos.2 hdet).ne', Real.log_rpow h2π,
    Real.log_sqrt hdet.le, hlog, hdV, Real.log_div h2π.ne' hγ.ne', ← hdim]
  have hfin : (∑ b ∈ Sset, lb hG hmn ω K b (extP hmn b (restrP Finset.univ fun _ => 1)) Φ) =
      -2 * ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset.filter
        (fun X => IsPolymerC (S := S) (piSide (S := S) m n) X), Ed hG hmn ω K Sset X Φ := by
    rw [hsum, hpoly]
  rw [← htr] at hfin
  have hfin' : ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset.filter
      (fun X => IsPolymerC (S := S) (piSide (S := S) m n) X), Ed hG hmn ω K Sset X Φ =
      -(1 / 2) * ((LinearMap.trace ℝ (realOn hG (Sset : Set (SequenceIndex.LBond S))) A : ℝ) : ℂ) := by
    rw [hfin]; ring
  rw [hfin']
  push_cast
  ring

end WalkFamilies

end CoreLean
