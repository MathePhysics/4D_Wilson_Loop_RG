module

public import CoreLean.WalkW1Fields
public import CoreLean.WalkW3
public import CoreLean.WalkScalarDirichletExpansion
public import CoreLean.WalkDirichletConvergence

@[expose] public section

/-! # (W4) for the walks of `G′`

BALABAN_CORE.tex, l. 9815–9826. The Neumann series of `G′` grouped by the number of steps is the sum over the walks of
each length (`scalar_dirichlet_walk_level`); the walks indexed by `J` (first cube in `𝒟`, consecutive cubes adjacent)
are regrouped by their length (`hasSum_walks`), the terms whose first cube is not in `𝒟` vanish (`h̄_□ = 0`), and the
sum over `J` converges absolutely at every site because only the walks whose first cube contains the block of the
site contribute there (`ScalarWalkExpansionClaims`). -/

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay
open CompressedInverse SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

section Regroup

variable {Q : Type*} [Fintype Q] (adj : Q → Q → Prop) (P : Q → Prop)

/-- The walks with first cube in `P` and consecutive cubes adjacent. -/
abbrev WalkIdx := {w : Q × List Q // P w.1 ∧ List.IsChain adj (w.1 :: w.2)}

/-- The walks of length `n` are the tuples `Fin n → Q` with the same two conditions. -/
def fibreEquiv (n : ℕ) :
    {x : Q × (Fin n → Q) // P x.1 ∧ List.IsChain adj (x.1 :: List.ofFn x.2)} ≃
      ((fun j : WalkIdx adj P => j.1.2.length) ⁻¹' {n}) where
  toFun x := ⟨⟨(x.1.1, List.ofFn x.1.2), x.2⟩, by simp⟩
  invFun j := ⟨(j.1.1.1, fun i => j.1.1.2.getD i j.1.1.1), j.1.2.1, by
    rw [ofFn_getD_eq _ _ (show j.1.1.2.length = n from j.2)]
    exact j.1.2.2⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      simp
  right_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (ofFn_getD_eq _ _ (show j.1.1.2.length = n from j.2))

lemma sum_subtype_ite {α E : Type*} [Fintype α] [AddCommMonoid E] (p : α → Prop) [DecidablePred p]
    (g : α → E) : ∑ a : {a // p a}, g a = ∑ a, if p a then g a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) g).symm

open Classical in
/-- The sum over the walks of length `n`. -/
lemma tsum_fibre {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (w : Q → List Q → E) (n : ℕ) :
    ∑' j : ((fun j : WalkIdx adj P => j.1.2.length) ⁻¹' {n}), w j.1.1.1 j.1.1.2 =
      ∑ q, ∑ f : Fin n → Q, if P q ∧ List.IsChain adj (q :: List.ofFn f) then w q (List.ofFn f) else 0 := by
  refine ((fibreEquiv adj P n).tsum_eq (fun j => w j.1.1.1 j.1.1.2)).symm.trans ?_
  rw [tsum_fintype]
  change ∑ x : {x : Q × (Fin n → Q) // P x.1 ∧ List.IsChain adj (x.1 :: List.ofFn x.2)},
    w x.1.1 (List.ofFn x.1.2) = _
  rw [sum_subtype_ite (fun x : Q × (Fin n → Q) => P x.1 ∧ List.IsChain adj (x.1 :: List.ofFn x.2))
    (fun x => w x.1 (List.ofFn x.2)), Fintype.sum_prod_type]

open Classical in
/-- **Regrouping by length**: a summable family on the walks whose sums over the walks of each length form a
series with sum `a` has sum `a`. -/
theorem hasSum_walks {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (w : Q → List Q → E) (T : ℕ → E)
    {a : E}
    (hT : ∀ n, T n = ∑ q, ∑ f : Fin n → Q,
      if List.IsChain adj (q :: List.ofFn f) then w q (List.ofFn f) else 0)
    (hw0 : ∀ q l, ¬ P q → w q l = 0) (ha : HasSum T a)
    (hs : Summable fun j : WalkIdx adj P => w j.1.1 j.1.2) :
    HasSum (fun j : WalkIdx adj P => w j.1.1 j.1.2) a := by
  have h1 := hs.hasSum.tsum_fiberwise (fun j : WalkIdx adj P => j.1.2.length)
  have h2 : (fun n => ∑' j : ((fun j : WalkIdx adj P => j.1.2.length) ⁻¹' {n}), w j.1.1.1 j.1.1.2) = T := by
    funext n
    refine (tsum_fibre adj P w n).trans ?_
    rw [hT n]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    by_cases hq : P q
    · simp [hq]
    · simp [hq, hw0 q _ hq]
  have h3 : HasSum T (∑' j : WalkIdx adj P, w j.1.1 j.1.2) := h2 ▸ h1
  rw [ha.unique h3]
  exact hs.hasSum

open Classical in
/-- **Summability on the walks** of a family of functions on a finite set, from summable bounds of the sums of the
norms over the walks of each length at every point. -/
theorem summable_walks_pi {X M : Type*} [Fintype X] [NormedAddCommGroup M] [CompleteSpace M]
    (w : Q → List Q → X → M) (c : X → ℕ → ℝ) (hc : ∀ x, Summable (c x))
    (hle : ∀ x n, ∑ q, ∑ f : Fin n → Q,
      (if P q ∧ List.IsChain adj (q :: List.ofFn f) then ‖w q (List.ofFn f) x‖ else 0) ≤ c x n) :
    Summable fun j : WalkIdx adj P => w j.1.1 j.1.2 := by
  refine Pi.summable.2 fun x => Summable.of_norm ?_
  have hnn : 0 ≤ fun j : WalkIdx adj P => ‖w j.1.1 j.1.2 x‖ := fun j => norm_nonneg _
  refine (summable_partition hnn (s := fun n => (fun j : WalkIdx adj P => j.1.2.length) ⁻¹' {n})
    (fun j => ⟨j.1.2.length, Set.mem_singleton _, fun n hn => (Set.mem_singleton_iff.1 hn).symm⟩)).2
    ⟨fun n => ?_, ?_⟩
  · have : Finite ((fun j : WalkIdx adj P => j.1.2.length) ⁻¹' {n}) := Finite.of_equiv _ (fibreEquiv adj P n)
    exact Summable.of_finite
  · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => norm_nonneg _) (fun n => ?_) (hc x)
    exact (tsum_fibre adj P (fun q l => ‖w q l x‖) n).le.trans (hle x n)

end Regroup

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- A nonzero Dirichlet cutoff at a site puts the block of the site among the blocks of the cube. -/
lemma cutoff_block_mem' {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)
    {x : Site (SequenceAverages.N0 S)} (hx : hWDir S hM hR hD q x ≠ 0) :
    (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q := by
  classical
  apply (mem_ptsB hM hR).mpr
  exact Finset.mem_filter.mpr ⟨bc_mem_detB S x, x, rfl, x,
    by rw [dinf_self'' S]; omega, dir_cutoff_ne_zero hM hR hD hx⟩

/-- A walk term vanishes at the sites outside the blocks of its first cube. -/
lemma walkTerm_apply_eq_zero {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (Δ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (G : Cube S hM hR → Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 S)} (hx : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∉ ptsB hM hR q) :
    WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f x = 0 := by
  have h0 : hWDir S hM hR hD q x = 0 := by
    by_contra h
    exact hx (cutoff_block_mem' hD q h)
  rw [walkTerm_eq_first_mul]
  change (hWDir S hM hR hD q x : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ) = 0
  rw [h0, Complex.ofReal_zero, zero_smul]

/-- A walk term vanishes when its first cube is not in `𝒟`. -/
lemma walkTerm_eq_zero_of_not_InD {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (Δ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (G : Cube S hM hR → Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    {q : Cube S hM hR} (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q) (l : List (Cube S hM hR)) :
    WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l = 0 := by
  rw [walkTerm_eq_first_mul]
  have hH : hCDir (N := N) S hM hR hD q = 0 := by
    apply LinearMap.ext
    intro f
    funext x
    change (hWDir S hM hR hD q x : ℂ) • f x = 0
    rw [show hWDir S hM hR hD q x = 0 by simp [hWDir, Domains.hpu, hq], Complex.ofReal_zero, zero_smul]
  rw [hH, zero_mul]

lemma clm_pow_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (R : Module.End ℂ V) (n : ℕ) (f : V) :
    ((LinearMap.toContinuousLinearMap R) ^ n) f = (R ^ n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact ih (R f)

open Classical in
/-- **(W4), abstract form**: if the levels `A Rⁿ` of a Neumann series with sum `L` (convergent in operator norm)
are the sums of the walk terms of length `n`, and the walk terms are absolutely summable at every site over the walks
whose first cube contains the block of the site, then the walk terms indexed by `J` have sum `c • L f`. -/
theorem walk_hasSum_of_levels {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (Δ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (G : Cube S hM hR → Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (A R L : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (hLevel : ∀ n : ℕ, A * R ^ n = ∑ q : Cube S hM hR, ∑ g : Fin n → Cube S hM hR,
      if List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: List.ofFn g)
        then WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q (List.ofFn g) else 0)
    (hAbs : ∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)),
      Summable (fun n : ℕ =>
        ∑ w : (Σ q : {q : Cube S hM hR // (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q},
          {l : Fin n → Cube S hM hR // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}),
          ‖WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G w.1.1 (List.ofFn w.2.1) f x‖))
    (hSeries : SummableIn (normSeminorm ℂ _)
      (fun n => LinearMap.toContinuousLinearMap A * LinearMap.toContinuousLinearMap R ^ n)
      (LinearMap.toContinuousLinearMap L))
    (c : ℂ) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
        (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G j.1.1 j.1.2) f) ((c • L) f) := by
  let H := hCDir (N := N) S hM hR hD
  let adj := scalarDirichletAdjacent hM hR hD
  let InD := (toDomainsDirichlet S hM hR hD).InD
  -- the Neumann series converges in operator norm
  obtain ⟨hs1, hs2⟩ := hSeries
  simp only [coe_normSeminorm] at hs1 hs2
  have hOp := (Summable.of_norm hs1).hasSum_iff_tendsto_nat.2 (tendsto_iff_norm_sub_tendsto_zero.2 hs2)
  have hF := (ContinuousLinearMap.apply ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) f).hasSum hOp
  -- the terms at `f`
  let w : Cube S hM hR → List (Cube S hM hR) → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
    fun q l => WalksG.walkTerm Δ H G q l f
  have hT : ∀ n, (LinearMap.toContinuousLinearMap A * LinearMap.toContinuousLinearMap R ^ n) f =
      ∑ q, ∑ g : Fin n → Cube S hM hR, if List.IsChain adj (q :: List.ofFn g) then w q (List.ofFn g) else 0 := by
    intro n
    change A (((LinearMap.toContinuousLinearMap R) ^ n) f) = _
    rw [clm_pow_apply]
    change (A * R ^ n) f = _
    rw [hLevel n]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> rfl
  have hw0 : ∀ q l, ¬ InD q → w q l = 0 := fun q l hq => by
    change WalksG.walkTerm Δ H G q l f = 0
    rw [walkTerm_eq_zero_of_not_InD hD Δ G hq l]
    rfl
  -- absolute summability at every site
  have hsum : Summable fun j : WalkIdx adj InD => w j.1.1 j.1.2 := by
    refine summable_walks_pi adj InD w (fun x n => ∑ v : (Σ q : {q : Cube S hM hR //
        (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q},
        {l : Fin n → Cube S hM hR // List.IsChain adj (q.1 :: List.ofFn l)}),
        ‖WalksG.walkTerm Δ H G v.1.1 (List.ofFn v.2.1) f x‖) (fun x => hAbs f x) ?_
    intro x n
    let g₁ := fun q : Cube S hM hR => ∑ l : {l : Fin n → Cube S hM hR // List.IsChain adj (q :: List.ofFn l)},
      ‖WalksG.walkTerm Δ H G q (List.ofFn l.1) f x‖
    refine le_of_le_of_eq ?_ ((Fintype.sum_sigma (fun v : (Σ q : {q : Cube S hM hR //
        (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q},
        {l : Fin n → Cube S hM hR // List.IsChain adj (q.1 :: List.ofFn l)}) =>
        ‖WalksG.walkTerm Δ H G v.1.1 (List.ofFn v.2.1) f x‖)).trans
      (sum_subtype_ite (fun q : Cube S hM hR => (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q)
        g₁)).symm
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hy : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q
    · rw [if_pos hy]
      refine le_of_le_of_eq ?_ (sum_subtype_ite (fun l : Fin n → Cube S hM hR => List.IsChain adj (q :: List.ofFn l))
        (fun l => ‖WalksG.walkTerm Δ H G q (List.ofFn l) f x‖)).symm
      refine Finset.sum_le_sum fun g _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact norm_nonneg _
      · exact le_rfl
    · rw [if_neg hy]
      refine le_of_eq (Finset.sum_eq_zero fun g _ => ?_)
      split_ifs
      · change ‖WalksG.walkTerm Δ H G q (List.ofFn g) f x‖ = 0
        rw [walkTerm_apply_eq_zero hD Δ G q _ f hy, norm_zero]
      · rfl
  exact (hasSum_walks adj InD w _ hT hw0 hF hsum).const_smul c

open Classical in
/-- **(W4) for the walks of `G′`**: at a configuration with the walk expansion of the levels and the convergent
Neumann series, the walk terms indexed by `J` have sum `c • (Δ'_𝖺)^{-1} f` for every source `f`. -/
theorem scalar_walk_hasSum {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (V : Config N (SequenceAverages.N0 S))
    (hClaims : ScalarWalkExpansionClaims hM hR hme heM hD V)
    (hSeries : SummableIn (normSeminorm ℂ _)
      (fun n => LinearMap.toContinuousLinearMap (WalksG.G0 (hCDir (N := N) S hM hR hD)
          (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q))) *
        LinearMap.toContinuousLinearMap (piD (S.ef ⁻¹' ΩD) *
          WalksG.Rp (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD)
            (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q)) *
          piD (S.ef ⁻¹' ΩD)) ^ n)
      (LinearMap.toContinuousLinearMap (cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)))))
    (c : ℂ) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
        (c • WalksG.walkTerm (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD)
          (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q))
          j.1.1 j.1.2) f)
      ((c • cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))) f) := by
  obtain ⟨-, -, -, -, hLevel, hAbs⟩ := hClaims
  exact walk_hasSum_of_levels hD _ _ _ _ _ hLevel hAbs hSeries c f

end CoreLean.WalkFamilies
