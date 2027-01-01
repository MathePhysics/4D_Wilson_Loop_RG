module

public import CoreLean.WilsonLoop.Core.NestedScalarProjection

/-!
# The Dirichlet scalar operator of a field controlled near the domain

## Main statements

* `SmallFieldDecay.DU_eq_zero_of_Phi_cstar_eq_zero`: the scalar form of a unitary field and
  unitary transports vanishes only at covariantly constant functions.
* `SmallFieldDecay.Phi_congr_of_support`: on functions which vanish off a domain, the form reads
  only the links which meet the domain and the transports to its points.
* `BlockFormDirichlet.unitG'_of_unitary_near`: `Δ'` is invertible on a domain other than the
  torus if the links which meet the domain and the averaging transports to its points are
  unitary.

## Implementation notes

We replace the links and transports which the form does not read by `1`.
`BlockFormDirichlet.unitG'_of_ne_univ` is the case where all links and transports are unitary.

## References

Core `def:landau-operators`, `thm:propagators`(i), Supplement `prop:data-operators`(i).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators SequenceSymmetry SFBounds CompressedInverse
  PairConcrete SmallFieldBlocks SmallFieldDecay ConcretePairing Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace SmallFieldDecay

/-- The scalar form of Core `def:landau-operators` at a unitary field and unitary averaging
transports is a sum of squares, so it vanishes only if the covariant differences do. -/
theorem DU_eq_zero_of_Phi_cstar_eq_zero [NeZero N] {n : ℕ} [NeZero n] (S : DomSeq n)
    {U : Config N n} {W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ∀ y x, (W y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {f : Site n → Mat}
    (h : Phi S U W f (cstar f) = 0) (μ : Fin 4) (x : Site n) : DU U f μ x = 0 := by
  have hhs (Z : Mat) : (ntr (Z * Z.conjTranspose)).re = hs2 Z := by rw [ntr_mul_comm, hs2]
  have hre := congrArg Complex.re h
  rw [Phi, Complex.add_re, Complex.zero_re] at hre
  simp only [Complex.re_sum, DU_cstar U hU, avgW_cstar S W hW, Complex.re_ofReal_mul, hhs] at hre
  have h₁ : 0 ≤ ∑ y ∈ detB S, aseq 1 S.L (S.sc y) * (S.L : ℝ) ^ (2 * S.sc y) *
      hs2 (avgW S W y f) := Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (aseq_pos one_pos _ _).le (by positivity)) (hs2_nonneg _)
  have h₂ (x) : 0 ≤ ∑ μ : Fin 4, hs2 (DU U f μ x) := Finset.sum_nonneg fun _ _ ↦ hs2_nonneg _
  have h₃ : ∑ x, ∑ μ : Fin 4, hs2 (DU U f μ x) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun x _ ↦ h₂ x)
  have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ h₂ x).1 h₃ x (Finset.mem_univ x)
  have h₅ := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ hs2_nonneg _).1 h₄ μ (Finset.mem_univ μ)
  exact eq_zero_of_hs (by simp [hs, h₅])

/-- On functions which vanish off a domain, the scalar form of Core `def:landau-operators` reads
only the links with an end in the domain and the transports to its points. -/
theorem Phi_congr_of_support {n : ℕ} [NeZero n] (S : DomSeq n) {U U' : Config N n}
    {W W' : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {D : Set (Site n)}
    (hU : ∀ μ x, x ∈ D ∨ x + unit _ μ ∈ D → U μ x = U' μ x)
    (hW : ∀ y ∈ detB S, ∀ x ∈ Blk S (S.sc y) y, x ∈ D → W y x = W' y x) {f g : Site n → Mat}
    (hf : ∀ x ∉ D, f x = 0) (hg : ∀ x ∉ D, g x = 0) : Phi S U W f g = Phi S U' W' f g := by
  have hAd (V : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad V (0 : Mat) = 0 := by simp [Ad]
  have hDU {k : Site n → Mat} (hk : ∀ x ∉ D, k x = 0) (μ x) : DU U k μ x = DU U' k μ x := by
    by_cases hx : x ∈ D ∨ x + unit _ μ ∈ D
    · rw [DU, DU, hU μ x hx]
    · rw [DU, DU, hk _ (not_or.1 hx).2, hAd, hAd]
  have hav {k : Site n → Mat} (hk : ∀ x ∉ D, k x = 0) (y) (hy : y ∈ detB S) :
      avgW S W y k = avgW S W' y k := by
    rw [avgW_blk _ _ hy, avgW_blk _ _ hy]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hxD : x ∈ D
    · rw [hW y hy x hx hxD]
    · rw [hk x hxD, hAd, hAd]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_)
    (Finset.sum_congr rfl fun y hy ↦ ?_)
  · rw [hDU hf, hDU hg]
  · rw [hav hf y hy, hav hg y hy]

end SmallFieldDecay

namespace BlockFormDirichlet

variable [NeZero N]

/-- Core `thm:propagators`(i) for the scalar operator at a field controlled near the domain only:
`Δ'` is invertible on a domain which is not the torus if the links with an end in the domain and
the averaging transports to its points are unitary. Nothing is assumed about the other links. -/
theorem unitG'_of_unitary_near (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    {U : Config N (SequenceAverages.N0 S)} {D : Set (Site (SequenceAverages.N0 S))}
    (hD : D ≠ Set.univ)
    (hU : ∀ μ x, x ∈ D ∨ x + unit _ μ ∈ D → (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, x ∈ D →
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ ↦ True) logM U 1)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem D).1 hD
  refine isUnit_ckern_of_star (pairForm0 (aC S)) (piF0_idem hG D) (piF0_symm hG D _)
    (piF0_star hG D) fun f hf h ↦ ?_
  have hoff (x) (hx : x ∉ D) : f x = 0 := by
    rw [← hf]
    exact Set.indicator_of_notMem hx fun y ↦ piProj hG (f y)
  -- Replace the links and transports which the form does not read on `f` by `1`.
  obtain ⟨U', hU', hUU'⟩ : ∃ U' : Config N (SequenceAverages.N0 S), U'.IsGaugeField ∧
      ∀ μ x, x ∈ D ∨ x + unit _ μ ∈ D → U μ x = U' μ x :=
    ⟨fun μ x ↦ if x ∈ D ∨ x + unit _ μ ∈ D then U μ x else 1, fun μ x ↦ by
      dsimp only
      split_ifs with hx
      exacts [hU μ x hx, one_mem _], fun _ _ hx ↦ (ite_eq_left hx).symm⟩
  obtain ⟨W', hW', hWW'⟩ : ∃ W' : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) →
      (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y x, (W' y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, x ∈ D →
        Wf S U y x = W' y x :=
    ⟨fun y x ↦ if y ∈ detB S.toDomSeq ∧ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y ∧ x ∈ D then
      Wf S U y x else 1, fun y x ↦ by
      dsimp only
      split_ifs with hx
      exacts [hW y hx.1 x hx.2.1 hx.2.2, one_mem _],
      fun _ hy _ hx hxD ↦ (ite_eq_left ⟨hy, hx, hxD⟩).symm⟩
  have hoff' (x) (hx : x ∉ D) : cstar f x = 0 := by simp [cstar, hoff x hx]
  have hPhi : Phi S.toDomSeq U (Wf S U) f (cstar f) = 0 :=
    have e := (pairForm0_DeltaP S U f (cstar f)).symm.trans ((pairForm0_symm _ _ _).trans h)
    (mul_eq_zero.1 e).resolve_left (pow_ne_zero 2 (aC_ne S))
  rw [Phi_congr_of_support _ hUU' hWW' hoff hoff'] at hPhi
  refine eq_zero_of_D0L_eq_zero (aC_ne S) hU' ?_ (hoff x₀ hx₀)
  funext μ x
  rw [D0L_eq S, DU_eq_zero_of_Phi_cstar_eq_zero _ hU' hW' hPhi, smul_zero]
  rfl

end BlockFormDirichlet

end CoreLean
