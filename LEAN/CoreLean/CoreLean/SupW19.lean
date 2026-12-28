module

public import CoreLean.SupW18

@[expose] public section

/-! # Supports of `fac·G'^T_ω𝒟'`

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`: "the values of the terms vanish outside the support of the function
`h` of their first cube, and they depend on the argument on the support of that of their last cube"). The transposed walk
term reads its argument through `h_□𝒟'` with `□` its last cube (`walkT_congr_input`), and `h_□𝒟'g` at a site reads `g`
at the site and its neighbour (`cutoff_diffSel_congr`), which lie in `□̃⁴` (`nbr_mem_enl4`) and have their block centres
there (`bc_nbr_mem_enl4`): `supT_reads_last`, `supT_hread`. Its output is `h_{□'}` times a function, `□'` its first cube
(`walkT_zero_of_first`), so it vanishes on the blocks of the points of `𝐁` outside `□̃'⁴` (`cutoff_far`): `supT_hvan`,
`supT_vanish`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A neighbour of a site of the support of `h_□` lies in `□̃⁴`.** -/
lemma nbr_mem_enl4 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (r : Cube S hM hR) {x p : Fine} (h0 : hWDir S hM hR hD r x ≠ 0) (hp : Blocks.dinf p x ≤ 1) : p ∈ enl r 4 := by
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hh := dir_cutoff_ne_zero hM hR hD h0
  have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc x := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hd := near_of_close hM hR hqt hM3 (y' := x) (x2 := x) (x' := x)
    (by rw [dinf_self'' S]; push_cast; positivity) (by rw [dinf_self'' S]; omega) hh (p := p)
    (by have : (Blocks.dinf p x : ℝ) ≤ 1 := by exact_mod_cast hp
        linarith)
  show dist (S.ef p) (cubeC hM hR (q := r)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S r.1
  have := sM_pos (S := S) r.1
  push_cast
  linarith

omit [NeZero N] in
/-- **`h_□𝒟'g` reads `g` within the distance `1` of the support of `h_□`.** -/
lemma cutoff_diffSel_congr {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)
    (U : Config N (SequenceAverages.N0 S)) (𝒟' : Option (Bool × Fin 4)) {g g' : Fine → Mat}
    (h : ∀ x, hWDir S hM hR hD q x ≠ 0 → ∀ p, Blocks.dinf p x ≤ 1 → g p = g' p) :
    hCDir (N := N) S hM hR hD q (diffSel U 𝒟' g) = hCDir (N := N) S hM hR hD q (diffSel U 𝒟' g') := by
  funext x
  change (hWDir S hM hR hD q x : ℂ) • diffSel U 𝒟' g x = (hWDir S hM hR hD q x : ℂ) • diffSel U 𝒟' g' x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  congr 1
  rcases 𝒟' with _ | ⟨b', μ⟩
  · exact h x h0 x (by rw [dinf_self'' S]; omega)
  · rw [diffSel_some, diffSel_some]
    exact Dd_congr_at (!b') U μ (h x h0 x (by rw [dinf_self'' S]; omega)) (h x h0 _ (dinf_sh_le _ μ x))

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

omit [NeZero N] in
/-- **A transposed walk term vanishes where the cutoff of the first cube of its reversed walk vanishes.** -/
lemma walkT_zero_of_first {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}
    (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (g : Fine → Mat) {x : Fine}
    (hx : hWDir S hM hR hD (scalarWalkRev hD RW Fact.out q l hq hc).first.1 x = 0) :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l g x = 0 := by
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [rev_first_nil Fact.out hq hc] at hx
    rw [walkT_nil_eq hM hR hme heM hD]
    change (hWDir S hM hR hD q x : ℂ) • (_ : Mat) = 0
    rw [hx, Complex.ofReal_zero, zero_smul]
  · rw [rev_first Fact.out hq hc hl] at hx
    rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl, Pi.smul_apply, transposeFactor_eq hme heM hD]
    change ((-1 : ℂ) ^ l.length) • ((hWDir S hM hR hD qn x : ℂ) • (_ : Mat)) = 0
    rw [hx, Complex.ofReal_zero, zero_smul, smul_zero]

omit [NeZero N] in
open Classical in
/-- **(W1) the input of `fac·G'^T_ω𝒟'` is read on `□̃⁴` of the last cube of the reversed walk.** -/
lemma supT_reads_last {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    {RW : ℕ} (𝒟' : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (f : Fine → Mat) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD U q l *
        diffSel U 𝒟')) f =
      LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD U q l *
        diffSel U 𝒟')) ((sourceKind (N := N) (S := S)).rest
          (enl (scalarWalkRev hD RW Fact.out q l hq hc).last.1
            ((scalarWalkRev hD RW Fact.out q l hq hc).last.2 + 4)) f) := by
  rw [rev_last Fact.out hq hc]
  show supFac S 𝒟' • scalarDirichletWalkTLinear hM hR hme heM hD U q l (diffSel U 𝒟' f) =
    supFac S 𝒟' • scalarDirichletWalkTLinear hM hR hme heM hD U q l (diffSel U 𝒟' _)
  congr 1
  refine walkT_congr_input hme heM hD U q l (cutoff_diffSel_congr hD q U 𝒟' fun x hx p hp => ?_)
  have hp4 : p ∈ enl q (0 + 4) := by simpa using nbr_mem_enl4 hD hM₃ q hx hp
  show f p = if p ∈ enl q (0 + 4) then f p else 0
  simp [hp4]

omit [NeZero N] in
/-- **`fac·G'^T_ω𝒟'` reads its argument at the sites whose block centres lie in `□̃⁴` of its last cube.** -/
lemma supT_hread {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}
    (𝒟' : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (g g' : Fine → Mat)
    (h : ∀ x, SmallFieldBlocks.bc S.toDomSeq x ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).last.1 4 →
      g x = g' x) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD U q l *
        diffSel U 𝒟')) g =
      LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD U q l *
        diffSel U 𝒟')) g' := by
  rw [rev_last Fact.out hq hc] at h
  show supFac S 𝒟' • scalarDirichletWalkTLinear hM hR hme heM hD U q l (diffSel U 𝒟' g) =
    supFac S 𝒟' • scalarDirichletWalkTLinear hM hR hme heM hD U q l (diffSel U 𝒟' g')
  congr 1
  exact walkT_congr_input hme heM hD U q l (cutoff_diffSel_congr hD q U 𝒟' fun x hx p hp =>
    h p (bc_nbr_mem_enl4 hD hq hx hp))

omit [NeZero N] in
/-- **`fac·G'^T_ω𝒟'` vanishes on the blocks of the points of `𝐁` outside `□̃⁴` of the first cube of the reversed
walk**, at every configuration. -/
lemma supT_hvan {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM) {RW : ℕ}
    (𝒟' : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∉ enl (scalarWalkRev hD RW Fact.out q l hq hc).first.1 4) (x : Fine) (hx : x ∈ blockOf y) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD U q l *
      diffSel U 𝒟')) f x = 0 := by
  have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S hx
  show supFac S 𝒟' • scalarDirichletWalkTLinear hM hR hme heM hD U q l (diffSel U 𝒟' f) x = 0
  rw [walkT_zero_of_first hme heM hD U q l hq hc _ (cutoff_far hM₃ _ hy hxy), smul_zero]

omit [NeZero N] in
/-- **(W1) the output of `fac·G'^T_ω𝒟'` vanishes off the first cube of the reversed walk.** -/
lemma supT_vanish {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM) {RW : ℕ}
    (𝒟' : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∉ enl (scalarWalkRev hD RW Fact.out q l hq hc).first.1
      ((scalarWalkRev hD RW Fact.out q l hq hc).first.2 + 4)) :
    (sourceKind (N := N) (S := S)).blk U (LinearMap.toContinuousLinearMap (supFac S 𝒟' •
      (scalarDirichletWalkTLinear hM hR hme heM hD U q l * diffSel U 𝒟')) f) y = 0 := by
  have hr0 : (scalarWalkRev hD RW Fact.out q l hq hc).first.2 = 0 := by
    rcases hl : l.reverse with _ | ⟨qn, m⟩
    · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
      subst hl0
      rw [rev_first_nil Fact.out hq hc]
    · rw [rev_first Fact.out hq hc hl]
  have hy' : y.1 ∉ enl (scalarWalkRev hD RW Fact.out q l hq hc).first.1 4 := by simpa [hr0] using hy
  refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_)
    ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg U _ y)
  rw [supT_hvan hme heM hD hM₃ 𝒟' U q l hq hc f y hy' x (Finset.mem_coe.1 hx)]
  simp

end CoreLean.WalkFamilies
