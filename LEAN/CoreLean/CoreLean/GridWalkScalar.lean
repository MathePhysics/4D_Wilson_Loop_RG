module

public import CoreLean.GridGcube
public import CoreLean.GridWalkTerm
public import CoreLean.GridPUL

@[expose] public section

/-! # The scalar walk terms under grid maps

The cut-off `h_□` of a cube vanishes off `□̃⁰` (`hWDir_ne_enl`), which lies in the ball of `G'_□`
(`enl_zero_subset_ballC`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity

variable {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}

/-- **The cut-off of a cube vanishes off `□̃⁰`.** -/
lemma hWDir_ne_enl {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD)
    (q : (WalkBridge.toScales T hM hR).Idx) {x : Site (SequenceAverages.N0 T)} (h : hWDir T hM hR hD q x ≠ 0) :
    x ∈ enl q 0 := by
  refine mem_enl_of_phi_ne q fun hφ => h ?_
  show (toDomainsDirichlet T hM hR hD).hpu q (WalkBridge.lift T x) = 0
  unfold Domains.hpu
  split_ifs
  · rw [hφ, zero_div]
  · rfl

/-- **`□̃⁰` lies in the ball of `G'_□`**, of the radius `ρ₀ ≥ Ma_j`. -/
lemma enl_zero_subset_ballC {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hj : (q.1 : ℕ) ≤ T.k) :
    enl q 0 ⊆ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0) := by
  intro x hx
  have h1 : dist (T.ef x) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM T q.1 := hx
  have hsp : ∀ l, 0 ≤ sp T.L T.k l := fun l => (sp_pos (k := T.k) T.Lpos l).le
  have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
  have hsM := sM_pos (S := T) q.1
  show dist (T.ef x) (cubeC hM hR (q := q)) ≤
    (5 + (r : ℝ)) * sM T q.1 + 2 * ((T.L ^ e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp T.L T.k l
  have : (0 : ℝ) ≤ 2 * ((T.L ^ e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp T.L T.k l := by positivity
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  push_cast at h1
  nlinarith

section Factors

open SmallFieldDecay

variable {T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- The multiplication by a function. -/
def mulOp {m N : ℕ} (h : Site m → ℝ) (f : Site m → Matrix (Fin N) (Fin N) ℂ) : Site m → Matrix (Fin N) (Fin N) ℂ :=
  fun y => ((h y : ℝ) : ℂ) • f y

/-- **An operator which reads its argument on `B` and has its values there, under the transport on `X`**: when `τ` maps
`B ⊆ X` onto `B'` and the transport on `B` intertwines `G` and `G'`, so does the transport on `X`. -/
lemma cinv_transport_X {N : ℕ} (τ : GridMap T T' n X) {B : Set (Site (SequenceAverages.N0 T))}
    {B' : Set (Site (SequenceAverages.N0 T'))} (hBX : B ⊆ X) (hBmap : ∀ x ∈ B, τ.map x ∈ B')
    (hB' : ∀ y ∈ B', ∃ x ∈ B, τ.map x = y)
    (G : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ))
    (G' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ))
    (hG : ∀ g, G' (τ.transportL B g) = τ.transportL B (G g)) (hPG : ∀ g z, z ∉ B → G g z = 0)
    (hGP' : ∀ g, G' (piD B' g) = G' g) (w : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    G' (τ.transportL X w) = τ.transportL X (G w) := by
  have e1 : piD B' (τ.transportL X w) = τ.transportL B w := by
    funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨z, hz, rfl⟩ := hB' y hy
      rw [τ.transportL_map_mem _ (hBX hz) (hBX hz), τ.transportL_map_mem _ (hBX hz) hz]
    · exact (τ.transportL_nmem _ fun ⟨x, ⟨hxB, _⟩, hxy⟩ => hy (hxy ▸ hBmap x hxB)).symm
  rw [← hGP', e1, hG]
  funext y
  by_cases hy : ∃ z ∈ X, τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [τ.transportL_map_mem _ hz hz]
    by_cases hzB : z ∈ B
    · exact τ.transportL_map_mem _ hz hzB
    · rw [τ.transportL_map_nmem _ hz hzB, hPG w z hzB]
  · rw [τ.transportL_nmem _ fun ⟨x, ⟨_, hx⟩, hxy⟩ => hy ⟨x, hx, hxy⟩,
      τ.transportL_nmem _ fun ⟨x, ⟨_, hx⟩, hxy⟩ => hy ⟨x, hx, hxy⟩]

/-- **The factor `h G h` of a cube under a grid map**: when the supports of `h` and `h'` lie in `X` and its image,
`h' ∘ τ = h` where either side does not vanish, and the transport on `X` intertwines `G` and `G'`. -/
lemma F_transport {N : ℕ} (τ : GridMap T T' n X)
    (h : Site (SequenceAverages.N0 T) → ℝ) (h' : Site (SequenceAverages.N0 T') → ℝ)
    (hsupp : ∀ z, h z ≠ 0 → z ∈ X) (hsupp' : ∀ y, h' y ≠ 0 → ∃ z ∈ X, τ.map z = y)
    (hmap : ∀ z ∈ X, h z ≠ 0 ∨ h' (τ.map z) ≠ 0 → h' (τ.map z) = h z)
    (G : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ))
    (G' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ))
    (hG : ∀ g, G' (τ.transportL X g) = τ.transportL X (G g)) (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    mulOp h' (G' (mulOp h' (τ.transportL X v))) = τ.transportL X (mulOp h (G (mulOp h v))) := by
  have e1 : ∀ g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ, mulOp h' (τ.transportL X g) = τ.transportL X (mulOp h g) := fun g =>
    mul_transport τ h h' (fun z hz => ⟨hsupp z hz, hsupp z hz, hsupp z hz⟩) hsupp' hmap g
  rw [e1, hG, e1]

/-- **The factor `h G (hΔ - Δh)` of a cube under a grid map**: as `F_transport`, with `G` reading its argument on a set
`B` only, and `Δ`, `Δ'` agreeing at the sites of `B` and their images on `v`, `hv` and their transports. -/
lemma E_transport {N : ℕ} (τ : GridMap T T' n X) {B : Set (Site (SequenceAverages.N0 T))}
    {B' : Set (Site (SequenceAverages.N0 T'))} (hBX : B ⊆ X) (hBmap : ∀ x ∈ B, τ.map x ∈ B')
    (hB' : ∀ y ∈ B', ∃ x ∈ B, τ.map x = y)
    (h : Site (SequenceAverages.N0 T) → ℝ) (h' : Site (SequenceAverages.N0 T') → ℝ)
    (hsupp : ∀ z, h z ≠ 0 → z ∈ X) (hsupp' : ∀ y, h' y ≠ 0 → ∃ z ∈ X, τ.map z = y)
    (hmap : ∀ z ∈ X, h z ≠ 0 ∨ h' (τ.map z) ≠ 0 → h' (τ.map z) = h z)
    (G : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ))
    (G' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ))
    (hG : ∀ g, G' (τ.transportL B g) = τ.transportL B (G g)) (hPG : ∀ g z, z ∉ B → G g z = 0)
    (hGP : ∀ g, G (piD B g) = G g) (hGP' : ∀ g, G' (piD B' g) = G' g)
    (Δ : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ))
    (Δ' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ))
    (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (hΔ1 : ∀ z ∈ B, Δ' (τ.transportL X v) (τ.map z) = Δ v z)
    (hΔ2 : ∀ z ∈ B, Δ' (mulOp h' (τ.transportL X v)) (τ.map z) = Δ (mulOp h v) z) :
    mulOp h' (G' (mulOp h' (Δ' (τ.transportL X v)) - Δ' (mulOp h' (τ.transportL X v)))) =
      τ.transportL X (mulOp h (G (mulOp h (Δ v) - Δ (mulOp h v)))) := by
  -- the commutators agree on the sets `B`, `B'`
  have hK : piD B' (mulOp h' (Δ' (τ.transportL X v)) - Δ' (mulOp h' (τ.transportL X v))) =
      τ.transportL B (piD B (mulOp h (Δ v) - Δ (mulOp h v))) := by
    funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨z, hz, rfl⟩ := hB' y hy
      rw [τ.transportL_map_mem _ (hBX hz) hz, piD_apply, ite_eq_left_of_eq_true _ _ (eq_true hz)]
      simp only [Pi.sub_apply, mulOp]
      rw [hΔ1 z hz, hΔ2 z hz]
      congr 2
      by_cases h1 : h z ≠ 0 ∨ h' (τ.map z) ≠ 0
      · rw [hmap z (hBX hz) h1]
      · push Not at h1
        rw [h1.1, h1.2]
    · refine (τ.transportL_nmem _ fun ⟨x, ⟨hxB, _⟩, hxy⟩ => hy (hxy ▸ hBmap x hxB)).symm
  have hX := cinv_transport_X τ hBX hBmap hB' G G' hG hPG hGP' (mulOp h (Δ v) - Δ (mulOp h v))
  have e2 : G' (mulOp h' (Δ' (τ.transportL X v)) - Δ' (mulOp h' (τ.transportL X v))) =
      τ.transportL X (G (mulOp h (Δ v) - Δ (mulOp h v))) := by
    rw [← hX, ← hGP', hK, ← hGP' (τ.transportL X _)]
    congr 1
    funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨z, hz, rfl⟩ := hB' y hy
      rw [τ.transportL_map_mem _ (hBX hz) hz, τ.transportL_map_mem _ (hBX hz) (hBX hz), piD_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hz)]
    · exact τ.transportL_nmem _ fun ⟨x, ⟨hxB, _⟩, hxy⟩ => hy (hxy ▸ hBmap x hxB)
  rw [e2]
  exact mul_transport τ h h' (fun z hz => ⟨hsupp z hz, hsupp z hz, hsupp z hz⟩) hsupp' hmap _

end Factors

section Identification

open SmallFieldDecay CompressedInverse

/-- **The Dirichlet set of `G'_□`** is the part in `Ω_D` of the ball of the radius `ρ₀` of the local sequence. -/
lemma scalarCubeDir_eq {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM)
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] (q : (WalkBridge.toScales T hM hR).Idx)
    (hq : (toDomainsDirichlet T hM hR hD).InD q) (hj : (q.1 : ℕ) ≤ T.k) :
    scalarCubeDir hM hR hme heM hD q = T.ef ⁻¹' ΩD ∩ ballC q ((cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0) := by
  unfold scalarCubeDir
  rw [dite_eq_left_of_eq_true (eq_true hq)]
  rfl

/-- **The operator of `G'_□`** is `Δ'_𝖺(𝐔)` of the local sequence. -/
lemma scalarCubeOp_eq {N : ℕ} {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM)
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] (U : Config N (SequenceAverages.N0 T))
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (toDomainsDirichlet T hM hR hD).InD q) (hj : (q.1 : ℕ) ≤ T.k) :
    scalarCubeOp hM hR hme heM hD U q =
      DeltaS ((cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom U) := by
  unfold scalarCubeOp
  rw [dite_eq_left_of_eq_true (eq_true hq)]
  rfl

end Identification

section WalkSeqDomains

open RetainedUnit

/-- **The domains of the walk sequences at sites of the region of the step**: at `x` and `τ(x)`, both in `Ω_{n+1}`
of their old sequences, the walk sequences have the domains `Ω_n` and not `Ω_{n+1}`. -/
lemma walkSeq_dom_iff (S S' : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    {x' : Site (SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))} (hx : S.ef x ∈ S.Ω (n + 1))
    (hx' : S'.ef x' ∈ S'.Ω (n + 1)) (i : ℕ) (hi : n ≤ i) (hi' : i ≤ n + 1) :
    ((walkSeq S' n mw hmw' hC').ef x' ∈ (walkSeq S' n mw hmw' hC').Ω i ↔
      (walkSeq S n mw hmw hC).ef x ∈ (walkSeq S n mw hmw hC).Ω i) := by
  show (S'.ef x' ∈ if i ≤ n then S'.Ω i else ∅) ↔ (S.ef x ∈ if i ≤ n then S.Ω i else ∅)
  by_cases h : i ≤ n
  · have hin : i = n := by omega
    subst hin
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨fun _ => S.Ω_succ _ hx, fun _ => S'.Ω_succ _ hx'⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact Iff.rfl

/-- **The scales of the walk sequence of the step are at most `n`**: it has no domain of an index above `n`. -/
lemma walkSeq_sc_le (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))) : (walkSeq S n mw hmw hC).toDomSeq.sc z ≤ n := by
  by_contra h
  push Not at h
  have hz := (walkSeq S n mw hmw hC).toDomSeq.mem_sc z
  have e : (walkSeq S n mw hmw hC).Ω ((walkSeq S n mw hmw hC).toDomSeq.sc z) = ∅ := by
    show (oldSeq S n).Ω _ = ∅
    exact oldSeq_Ω_gt S h
  have hz' : (walkSeq S n mw hmw hC).ef z ∈ (walkSeq S n mw hmw hC).Ω ((walkSeq S n mw hmw hC).toDomSeq.sc z) := hz
  rw [e] at hz'
  exact hz'

end WalkSeqDomains

section WalkSeqCutoffs

open RetainedUnit LatticePaths

/-- The offsets of the sites of `□̃⁰` from the site below the centre are at most `L^{m_M + j}`. -/
lemma abs_vma_enl_zero (q : (WalkBridge.toScales T hM hR).Idx) {z : Site (SequenceAverages.N0 T)} (hz : z ∈ enl q 0)
    (ν : Fin 4) : |(z ν - ciSite q ν).valMinAbs| ≤ ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by
  rw [mem_enl_iff_vma] at hz
  obtain ⟨h1, h2⟩ := hz ν
  simp only [zero_add, Nat.cast_one, one_mul] at h1 h2
  rw [abs_le]
  constructor <;> omega

/-- **The cut-offs of a cube and of its image agree at the sites of `□̃⁰` and their images**, for the box of the
radius `3L^{m_w+n}` around the site below the centre in `X`. -/
theorem hWDir_map_near (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {ΩD' : Set (Tor (ellT (walkSeq S' n mw hmw' hC').L (walkSeq S' n mw hmw' hC').mT))} (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hcorr : τ.LayersCorr)
    (hDcorr : ∀ x ∈ X, (walkSeq S' n mw hmw' hC').ef (τ.map x) ∈ ΩD' ↔ (walkSeq S n mw hmw hC).ef x ∈ ΩD)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (q.1 : ℕ) ≤ n)
    (href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X)
    (hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X)
    (hbox3 : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((S.L ^ (mw + n) : ℕ) : ℤ)) → ofs (ciSite q) w ∈ X)
    {z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hzX : z ∈ X) (hz : z ∈ enl q 0) :
    hWDir (walkSeq S' n mw hmw' hC') hM' hR' hD' (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (τ.map z) =
      hWDir (walkSeq S n mw hmw hC) hM hR hD q z := by
  have hP : ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right S.Lpos (by omega)
  have hP0 : (0 : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := by positivity
  have hsmZ : 8 * ((S.L ^ (mw + n) : ℕ) : ℤ) < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := by
    exact_mod_cast hsm
  have hoz : ∀ ν, |(z ν - ciSite q ν).valMinAbs| ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := fun ν =>
    (abs_vma_enl_zero q hz ν).trans hP
  refine hpu_map_L S S' hk hL mw hmw hmw' hC hC' hD hD' τ hcorr hDcorr hzX (fun w hw => ?_) hsm hsm' q
    (by omega) href hci
  rw [ofs_vma (ciSite q) w]
  refine hbox3 _ fun ν => ?_
  have e : w ν - ciSite q ν = (w ν - z ν) + (z ν - ciSite q ν) := by ring
  have h1 := hw ν
  have h2 := hoz ν
  show |(w ν - ciSite q ν).valMinAbs| ≤ _
  rw [e, vma_add_of_small _ _ h1 h2 (by omega)]
  exact (abs_add_le _ _).trans (by omega)

end WalkSeqCutoffs

section ScalarFactor

open RetainedUnit LatticePaths SmallFieldDecay CompressedInverse

/-- The multiplication by the cut-off of a cube. -/
lemma hCDir_eq_mulOp {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) (q : (WalkBridge.toScales T hM hR).Idx)
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    hCDir (N := N) T hM hR hD q f = mulOp (hWDir T hM hR hD q) f := rfl

/-- **The sites of the ball of a cube of `𝒟` have scales at most one above the level of the cube**: the radius `ρ₀`
of the ball is at most `6M_wa_j` (`rho_zero_add_le`), below `10M_wa_j` (`sc_le_of_near10`). -/
lemma sc_le_of_ballC {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR ΩD) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) {q : Cube T hM hR}
    (hq : (toDomainsDirichlet T hM hR hD).InD q) (hj : (q.1 : ℕ) ≤ T.k) {z : Site (SequenceAverages.N0 T)}
    (hz : z ∈ ballC q ((cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)) :
    T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := by
  have hq' := inD_of_inDdir T hM hR hD hq
  have hρ : (cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 + 3 * eta T.L T.k ≤
      (((0 + 5 : ℕ) : ℝ) + 1) * sM T q.1 := WalkLocal.rho_zero_add_le hM hR hme heM (r := 0) hq'
  have heta := eta_pos (k := T.k) T.Lpos
  have hs := WalkLocal.sM_pos (S := T) (q.1 : ℕ)
  refine sc_le_of_near10 hD hq (lt_of_le_of_lt hz ?_)
  push_cast at hρ
  linarith

/-- **The scales of the local sequence of a cube of `𝒟` are at most those of the sequence**: its domains `Ω_i(□)` lie in `Ω_i`,
for `i < j` since they lie in the ball of the radius `ρ₀` around the centre, which lies in `Ω_{j-1}` (`near_mem_prev`). -/
lemma cubeSpec_sc_le {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    (hD : GridDirichlet T hM hR ΩD) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) {q : Cube T hM hR}
    (hq : (toDomainsDirichlet T hM hR hD).InD q) (hj : (q.1 : ℕ) ≤ T.k) (z : Site (SequenceAverages.N0 T)) :
    ((cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z := by
  set D := cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q)) with hDdef
  set i := (D.toSeqDom).toDomSeq.sc z with hi
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · omega
  have hz : T.ef z ∈ D.Ωl i := (D.toSeqDom).toDomSeq.mem_sc z
  rw [D.Ωl_of_ne (by omega)] at hz
  have hz' : T.ef z ∈ D.tgt i := cellUnion_subset _ _ hz
  refine (T.toDomSeq.mem_iff z i).1 ?_
  show T.ef z ∈ T.Ω i
  have hDj : D.j = (q.1 : ℕ) := rfl
  rcases lt_trichotomy i D.j with h | h | h
  · rw [D.tgt_lt h] at hz'
    have hq' := inD_of_inDdir T hM hR hD hq
    have hρ : D.ρ 0 + 3 * eta T.L T.k ≤ (((0 + 5 : ℕ) : ℝ) + 1) * sM T q.1 := WalkLocal.rho_zero_add_le hM hR hme heM (r := 0) hq'
    have heta := eta_pos (k := T.k) T.Lpos
    have hs := WalkLocal.sM_pos (S := T) (q.1 : ℕ)
    have h1 := cubeSpec_rhoI_le (T := T) e m' 0 hme heM hj (cubeC hM hR (q := q)) i
    have h2 : rhoI D i = D.ρ i := by simp [rhoI, h.le]
    have h3 : dist (T.ef z) (cubeC hM hR (q := q)) ≤ 10 * sM T q.1 := by
      have h4 : dist (T.ef z) (cubeC hM hR (q := q)) ≤ D.ρ i := hz'
      rw [← h2] at h4
      push_cast at hρ
      linarith only [h4.trans h1, hρ, heta, hs]
    exact T.toDomSeq.Ω_anti (show i ≤ (q.1 : ℕ) - 1 by omega) (WalkLocal.near_mem_prev hR (isWalkCube_of_InD hM hR hq') (by omega) h3)
  · rw [h] at hz' ⊢
    rw [D.tgt_eq] at hz'
    exact hz'.2
  · by_cases h5 : i = D.j + 1
    · rw [h5] at hz' ⊢
      rw [D.tgt_succ] at hz'
      exact hz'.2
    · rw [D.tgt_gt (by omega)] at hz'
      exact absurd hz' (Set.notMem_empty _)

/-- **The factor `h G h` of a cube of the walk under a grid map**, in the walk sequences: the transport on `X` carries
`h_□G'_□h_□` to `h_{τ□}G'_{τ□}h_{τ□}`, for a cube of the level `n` of `𝒟` whose image belongs to `𝒟'`, with the box of
the radius `ρ_B ≥ R_d + R, 3L^{m_w+n}` around the site below its centre in `X`, where the configurations are related by
`τ`. -/
theorem scalarF_transport (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k)
    (hL : S'.L = S.L) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R)
    (hR4' : 4 ≤ S'.R) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {ΩD' : Set (Tor (ellT (walkSeq S' n mw hmw' hC').L (walkSeq S' n mw hmw' hC').mT))} (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD') [Fact (S'.IsWide ΩD')]
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hcorr : τ.LayersCorr) (hDcorr : ∀ x ∈ X, S'.ef (τ.map x) ∈ ΩD' ↔ S.ef x ∈ ΩD)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))
    {N : ℕ} {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ mw) (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (U' : Config N (SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hq' : (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q))
    (hqn : (q.1 : ℕ) ≤ n) (hjk : n + 1 ≤ S.k)
    (href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X)
    (hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X) (ρB Rd R : ℕ)
    (hbig : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (ρB : ℤ)) →
      ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) w ∈ X ∧ τ.CorrAt U U' (ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) w))
    (hρB : (Rd : ℤ) + R ≤ ρB) (hpuq : ∀ z ∈ X, z ∈ enl q 0 → hWDir (walkSeq S' n mw hmw' hC') hM' hR' hD' (τ.cubeMap (hM' := hM') (hR' := hR') hk q)
      (τ.map z) = hWDir (walkSeq S n mw hmw hC) hM hR hD q z)
    (hNB : 4 * (ρB : ℤ) < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ))
    (hNB' : 4 * (ρB : ℤ) < (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ))
    (hj : (q.1 : ℕ) ≤ (walkSeq S n mw hmw hC).k) (hj' : (q.1 : ℕ) ≤ (walkSeq S' n mw hmw' hC').k)
    (hsmall : (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) / 2 ≤ ellT S.L S.mT / 2)
    (hsmall' : (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) / 2 ≤ ellT S'.L S'.mT / 2)
    (hRd : (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 + eta S.L S.k ≤
      Rd * eta S.L S.k)
    (hRR : ∀ j', j' ≤ (q.1 : ℕ) + 1 →
      2 * (Blocks.half S.L j' : ℤ) + (radW (SequenceAverages.hS S) j' : ℤ) + 1 ≤ (R : ℤ))
    (hK : IsUnit (ckern (piD ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD ∩ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj
        (cubeC hM hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom U))))
    (hK' : IsUnit (ckern (piD ((walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
        ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U'))))
    (v : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → Matrix (Fin N) (Fin N) ℂ) :
    hCDir (N := N) _ hM' hR' hD' (τ.cubeMap hk q)
        (cinv (piD (scalarCubeDir hM' hR' hme heM hD' (τ.cubeMap hk q)))
          (scalarCubeOp hM' hR' hme heM hD' U' (τ.cubeMap hk q))
          (hCDir (N := N) _ hM' hR' hD' (τ.cubeMap hk q) (τ.transportL X v))) =
      τ.transportL X (hCDir (N := N) _ hM hR hD q
        (cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
          (hCDir (N := N) _ hM hR hD q v))) := by
  have hq1 : (q.1 : ℕ) ≤ n + 1 := by omega
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hRd0 : (0 : ℤ) ≤ Rd := by positivity
  have hρ' : (cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
      (cubeC hM' hR' (q := τ.cubeMap hk q))).ρ 0 =
      (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 := by
    have := cubeSpec_rhoI (T := walkSeq S n mw hmw hC) (T' := walkSeq S' n mw hmw' hC') hk hL rfl hme heM heM hj hj'
      (cubeC hM hR (q := q)) (cubeC hM' hR' (q := τ.cubeMap hk q)) (r := 0) 0
    simpa [rhoI] using this
  -- the ball of `G'_□` and its image
  have hball := τ.ballC_map (hM' := hM') (hR' := hR') hk hL rfl q hq1 href hci Rd hRd
    (fun w hw => (hbig w fun i => (hw i).trans (by omega)).1) (by omega)
  obtain ⟨hBX, hBmap, hB'⟩ := τ.clip_map (D := (walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (D' := (walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD') hball hDcorr
  -- the identification of the operators
  have e1 := scalarCubeDir_eq hme heM hD q hq hj
  have e2 := scalarCubeOp_eq hme heM hD U q hq hj
  have e3 : scalarCubeDir hM' hR' hme heM hD' (τ.cubeMap hk q) = (walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
      ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0) := by
    rw [← hρ']
    exact scalarCubeDir_eq hme heM hD' (τ.cubeMap hk q) hq' hj'
  have e4 : scalarCubeOp hM' hR' hme heM hD' U' (τ.cubeMap hk q) =
      DeltaS ((cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U') :=
    scalarCubeOp_eq hme heM hD' U' (τ.cubeMap hk q) hq' hj'
  rw [e1, e2, e3, e4]
  -- the supports of the cut-offs and the cut-offs at matching sites
  have hsupp : ∀ z, hWDir _ hM hR hD q z ≠ 0 → z ∈ X := fun z hz =>
    hball.1 (enl_zero_subset_ballC hme heM q hj (hWDir_ne_enl hD q hz))
  have hsupp' : ∀ y, hWDir _ hM' hR' hD' (τ.cubeMap hk q) y ≠ 0 → ∃ z ∈ X, τ.map z = y := fun y hy => by
    have h1 := enl_zero_subset_ballC (r := 0) hme heM (τ.cubeMap hk q) hj' (hWDir_ne_enl hD' _ hy)
    have h2 : y ∈ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
        ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0) := by
      show dist _ _ ≤ _
      rw [← hρ']
      exact h1
    obtain ⟨x, hx, hxy⟩ := hball.2.2 y h2
    exact ⟨x, hball.1 hx, hxy⟩
  have hmap : ∀ z ∈ X, hWDir _ hM hR hD q z ≠ 0 ∨ hWDir _ hM' hR' hD' (τ.cubeMap hk q) (τ.map z) ≠ 0 →
      hWDir _ hM' hR' hD' (τ.cubeMap hk q) (τ.map z) = hWDir _ hM hR hD q z := fun z hzX hz => by
    have hze : z ∈ enl q 0 := by
      rcases hz with h1 | h1
      · exact hWDir_ne_enl hD q h1
      · exact (τ.mem_enl_map hk hL rfl q hq1 href hci 0 hzX).2 (hWDir_ne_enl hD' _ h1)
    exact hpuq z hzX hze
  -- the local Green functions
  have hG := fun g => (Gcube_map τ hk hL rfl hme heM heM q (by omega) (by show (q.1 : ℕ) + 1 ≤ S.k; omega) hj hj' href hci hDcorr U U'
    (fun x hx i _ _ => hcorr x (hball.1 hx) i) hsmall hsmall' Rd R hRd hRR (cubeSpec_sc_le hD hme heM hq hj) (fun w hw => hbig w fun i => (hw i).trans hρB)
    (by omega) (by omega) hK hK' g).symm
  exact F_transport τ _ _ hsupp hsupp' hmap _ _ (cinv_transport_X τ hBX hBmap hB' _ _ hG
    (fun g z hz => by rw [← P_cinv (piD_idem _) g, piD_apply, ite_eq_right_of_eq_false _ _ (eq_false hz)])
    (fun g => cinv_P (piD_idem _) g)) v

/-- **The factor `h G K'(h)` of a cube of the walk under a grid map**, in the walk sequences: the transport on `X`
carries `h_□G'_□(h_□Δ - Δh_□)` to that of `τ□`, for a cube of the level `n` of `𝒟` whose image belongs to `𝒟'`, with the box of
the radius `ρ_B ≥ R_d + R, 3L^{m_w+n}` around the site below its centre in `X`, where the configurations are related by
`τ`. -/
theorem scalarE_transport (S S' : SeqDom) {n : ℕ} (hn : n < S.k) (hn' : n < S'.k) (hk : S'.k = S.k)
    (hL : S'.L = S.L) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R)
    (hR4' : 4 ≤ S'.R) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {ΩD' : Set (Tor (ellT (walkSeq S' n mw hmw' hC').L (walkSeq S' n mw hmw' hC').mT))} (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD') [Fact (S'.IsWide ΩD')]
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hcorr : τ.LayersCorr) (hDcorr : ∀ x ∈ X, S'.ef (τ.map x) ∈ ΩD' ↔ S.ef x ∈ ΩD)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))
    {N : ℕ} [NeZero N] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ mw) (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (U' : Config N (SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hq' : (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q))
    (hqn : (q.1 : ℕ) ≤ n) (hjk : n + 1 ≤ S.k)
    (href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X)
    (hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X) (ρB Rd R : ℕ)
    (hbig : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (ρB : ℤ)) →
      ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) w ∈ X ∧ τ.CorrAt U U' (ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) w))
    (hρB : (Rd : ℤ) + R ≤ ρB) (hpuq : ∀ z ∈ X, z ∈ enl q 0 → hWDir (walkSeq S' n mw hmw' hC') hM' hR' hD' (τ.cubeMap (hM' := hM') (hR' := hR') hk q)
      (τ.map z) = hWDir (walkSeq S n mw hmw hC) hM hR hD q z)
    (hNB : 4 * (ρB : ℤ) < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ))
    (hNB' : 4 * (ρB : ℤ) < (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ))
    (hj : (q.1 : ℕ) ≤ (walkSeq S n mw hmw hC).k) (hj' : (q.1 : ℕ) ≤ (walkSeq S' n mw hmw' hC').k)
    (hsmall : (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) / 2 ≤ ellT S.L S.mT / 2)
    (hsmall' : (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) / 2 ≤ ellT S'.L S'.mT / 2)
    (hRd : (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 + eta S.L S.k ≤
      Rd * eta S.L S.k)
    (hRR : ∀ j', j' ≤ (q.1 : ℕ) + 1 →
      2 * (Blocks.half S.L j' : ℤ) + (radW (SequenceAverages.hS S) j' : ℤ) + 1 ≤ (R : ℤ))
    (hK : IsUnit (ckern (piD ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD ∩ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj
        (cubeC hM hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom U))))
    (hK' : IsUnit (ckern (piD ((walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
        ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U'))))
    (v : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → Matrix (Fin N) (Fin N) ℂ) :
    scalarDirichletTransposeFactor hM' hR' hme heM hD' U' (τ.cubeMap (hM' := hM') (hR' := hR') hk q)
        (τ.transportL X v) =
      τ.transportL X (scalarDirichletTransposeFactor hM hR hme heM hD U q v) := by
  have hq1 : (q.1 : ℕ) ≤ n + 1 := by omega
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hRd0 : (0 : ℤ) ≤ Rd := by positivity
  have hρ' : (cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
      (cubeC hM' hR' (q := τ.cubeMap hk q))).ρ 0 =
      (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 := by
    have := cubeSpec_rhoI (T := walkSeq S n mw hmw hC) (T' := walkSeq S' n mw hmw' hC') hk hL rfl hme heM heM hj hj'
      (cubeC hM hR (q := q)) (cubeC hM' hR' (q := τ.cubeMap hk q)) (r := 0) 0
    simpa [rhoI] using this
  -- the ball of `G'_□` and its image
  have hball := τ.ballC_map (hM' := hM') (hR' := hR') hk hL rfl q hq1 href hci Rd hRd
    (fun w hw => (hbig w fun i => (hw i).trans (by omega)).1) (by omega)
  obtain ⟨hBX, hBmap, hB'⟩ := τ.clip_map (D := (walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (D' := (walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD') hball hDcorr
  -- the identification of the operators
  have e1 := scalarCubeDir_eq hme heM hD q hq hj
  have e2 := scalarCubeOp_eq hme heM hD U q hq hj
  have e3 : scalarCubeDir hM' hR' hme heM hD' (τ.cubeMap hk q) = (walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
      ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0) := by
    rw [← hρ']
    exact scalarCubeDir_eq hme heM hD' (τ.cubeMap hk q) hq' hj'
  have e4 : scalarCubeOp hM' hR' hme heM hD' U' (τ.cubeMap hk q) =
      DeltaS ((cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec (walkSeq S' n mw hmw' hC') e m' 0 hme heM q.1 hj'
          (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U') :=
    scalarCubeOp_eq hme heM hD' U' (τ.cubeMap hk q) hq' hj'
  unfold scalarDirichletTransposeFactor
  simp only []
  rw [e1, e2, e3, e4]
  -- the supports of the cut-offs and the cut-offs at matching sites
  have hsupp : ∀ z, hWDir _ hM hR hD q z ≠ 0 → z ∈ X := fun z hz =>
    hball.1 (enl_zero_subset_ballC hme heM q hj (hWDir_ne_enl hD q hz))
  have hsupp' : ∀ y, hWDir _ hM' hR' hD' (τ.cubeMap hk q) y ≠ 0 → ∃ z ∈ X, τ.map z = y := fun y hy => by
    have h1 := enl_zero_subset_ballC (r := 0) hme heM (τ.cubeMap hk q) hj' (hWDir_ne_enl hD' _ hy)
    have h2 : y ∈ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
        ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0) := by
      show dist _ _ ≤ _
      rw [← hρ']
      exact h1
    obtain ⟨x, hx, hxy⟩ := hball.2.2 y h2
    exact ⟨x, hball.1 hx, hxy⟩
  have hmap : ∀ z ∈ X, hWDir _ hM hR hD q z ≠ 0 ∨ hWDir _ hM' hR' hD' (τ.cubeMap hk q) (τ.map z) ≠ 0 →
      hWDir _ hM' hR' hD' (τ.cubeMap hk q) (τ.map z) = hWDir _ hM hR hD q z := fun z hzX hz => by
    have hze : z ∈ enl q 0 := by
      rcases hz with h1 | h1
      · exact hWDir_ne_enl hD q h1
      · exact (τ.mem_enl_map hk hL rfl q hq1 href hci 0 hzX).2 (hWDir_ne_enl hD' _ h1)
    exact hpuq z hzX hze
  -- the local Green functions
  have hG := fun g => (Gcube_map τ hk hL rfl hme heM heM q (by omega) (by show (q.1 : ℕ) + 1 ≤ S.k; omega) hj hj' href hci hDcorr U U'
    (fun x hx i _ _ => hcorr x (hball.1 hx) i) hsmall hsmall' Rd R hRd hRR (cubeSpec_sc_le hD hme heM hq hj) (fun w hw => hbig w fun i => (hw i).trans hρB)
    (by omega) (by omega) hK hK' g).symm
  -- the restriction to the Dirichlet domains commutes with the transport on `X`
  have hPD : piD ((walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD') (τ.transportL X v) =
      τ.transportL X (piD ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) v) := by
    funext y
    rw [piD_apply]
    by_cases hy : ∃ z ∈ X, τ.map z = y
    · obtain ⟨z, hz, rfl⟩ := hy
      have hc : τ.map z ∈ (walkSeq S' n mw hmw' hC').ef ⁻¹' ΩD' ↔ z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' ΩD := hDcorr z hz
      rw [τ.transportL_map_mem _ hz hz, τ.transportL_map_mem _ hz hz, piD_apply]
      by_cases h : z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' ΩD
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hc.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hc.1 h'))]
    · rw [τ.transportL_nmem _ fun ⟨x, ⟨_, hx⟩, hxy⟩ => hy ⟨x, hx, hxy⟩,
        τ.transportL_nmem _ fun ⟨x, ⟨_, hx⟩, hxy⟩ => hy ⟨x, hx, hxy⟩, ite_self]
  set v₁ := piD ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) v with hv₁
  have hoff : ∀ z ∈ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs z w ∈ X ∧
        τ.CorrAt U U' (ofs z w) := fun z hz w hw => by
    have hoz := fun μ => abs_vma_le_of_dist q hz hRd μ
    have e : ofs z w = ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q)
        ((fun μ => (z μ - ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q μ).valMinAbs) + w) := by
      conv_lhs => rw [ofs_vma (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) z]
      rw [ofs_ofs]
    rw [e]
    refine hbig _ fun i => ?_
    rw [Pi.add_apply]
    have := hoz i
    have := hw i
    exact (abs_add_le _ _).trans (by omega)
  have hscz : ∀ z ∈ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      (walkSeq S' n mw hmw' hC').toDomSeq.sc (τ.map z) = (walkSeq S n mw hmw hC).toDomSeq.sc z := fun z hz =>
    τ.sc_map hk hcorr (hball.1 hz)
  have hscn : ∀ z ∈ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      (walkSeq S n mw hmw hC).toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := fun z hz => sc_le_of_ballC hD hme heM hq hj hz
  have hΔ1 : ∀ z ∈ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      DeltaS (walkSeq S' n mw hmw' hC').toDomSeq U' (SFBounds.Wf (walkSeq S' n mw hmw' hC') U')
        (τ.transportL X v₁) (τ.map z) =
      DeltaS (walkSeq S n mw hmw hC).toDomSeq U (SFBounds.Wf (walkSeq S n mw hmw hC) U) v₁ z := fun z hz =>
    seq_DeltaS_pt_gen τ hk hL U U' v₁ (τ.transportL X v₁) (hball.1 hz) (hscz z hz) (by have := hscn z hz; omega) R
      (hoff z hz) (fun w hw => τ.transportL_map_mem v₁ (hoff z hz w hw).1 (hoff z hz w hw).1)
      (hRR ((walkSeq S n mw hmw hC).toDomSeq.sc z) (by have := hscn z hz; omega)) (by omega) (by omega)
  have hΔ2 : ∀ z ∈ ballC q ((cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      DeltaS (walkSeq S' n mw hmw' hC').toDomSeq U' (SFBounds.Wf (walkSeq S' n mw hmw' hC') U')
        (mulOp (hWDir _ hM' hR' hD' (τ.cubeMap hk q)) (τ.transportL X v₁)) (τ.map z) =
      DeltaS (walkSeq S n mw hmw hC).toDomSeq U (SFBounds.Wf (walkSeq S n mw hmw hC) U)
        (mulOp (hWDir _ hM hR hD q) v₁) z := fun z hz =>
    seq_DeltaS_pt_gen τ hk hL U U' _ _ (hball.1 hz) (hscz z hz) (by have := hscn z hz; omega) R (hoff z hz)
      (fun w hw => by
        have hpX := (hoff z hz w hw).1
        simp only [mulOp]
        rw [τ.transportL_map_mem v₁ hpX hpX]
        by_cases h1 : hWDir _ hM hR hD q (ofs z w) ≠ 0 ∨
            hWDir _ hM' hR' hD' (τ.cubeMap hk q) (τ.map (ofs z w)) ≠ 0
        · rw [hmap _ hpX h1]
        · push Not at h1
          rw [h1.1, h1.2])
      (hRR ((walkSeq S n mw hmw hC).toDomSeq.sc z) (by have := hscn z hz; omega)) (by omega) (by omega)
  simp only [mul_apply_eq_comp, WalksG.Kp, LinearMap.sub_apply, hPD, ← hv₁, hCDir_eq_mulOp]
  exact E_transport τ hBX hBmap hB' _ _ hsupp hsupp' hmap _ _ hG
    (fun g z hz => by rw [← P_cinv (piD_idem _) g, piD_apply, ite_eq_right_of_eq_false _ _ (eq_false hz)])
    (fun g => cinv_P (piD_idem _) g) (fun g => cinv_P (piD_idem _) g) _ _ v₁ (fun z hz => hΔ1 z hz.2)
    (fun z hz => hΔ2 z hz.2)

end ScalarFactor

section WalkTerm

open SmallFieldDecay CompressedInverse

/-- **The transposed scalar walk terms under a grid map**: a cube map `φ` and a linear map `J` intertwining the first
factor `h G h` and the factors `h G K'(h)P_D` of the cubes of the walk intertwine the terms. -/
theorem walkTLinear_transport {N : ℕ} [NeZero N] {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {hM' : 12 ≤ T'.L ^ T'.mM} {hR' : 12 * T'.L ≤ T'.R} {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM)
    (heM' : e + 1 ≤ T'.mM) {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))}
    (hD : GridDirichlet T hM hR ΩD) (hD' : GridDirichlet T' hM' hR' ΩD')
    (J : (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ))
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (φ : (WalkBridge.toScales T hM hR).Idx → (WalkBridge.toScales T' hM' hR').Idx)
    (q : (WalkBridge.toScales T hM hR).Idx) (l : List (WalkBridge.toScales T hM hR).Idx)
    (hF : ∀ v, hCDir (N := N) T' hM' hR' hD' (φ q)
        (cinv (piD (scalarCubeDir hM' hR' hme heM' hD' (φ q))) (scalarCubeOp hM' hR' hme heM' hD' U' (φ q))
          (hCDir (N := N) T' hM' hR' hD' (φ q) (J v))) =
      J (hCDir (N := N) T hM hR hD q
        (cinv (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
          (hCDir (N := N) T hM hR hD q v))))
    (hE : ∀ c ∈ l, ∀ v, scalarDirichletTransposeFactor hM' hR' hme heM' hD' U' (φ c) (J v) =
      J (scalarDirichletTransposeFactor hM hR hme heM hD U c v))
    (v : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    scalarDirichletWalkTLinear hM' hR' hme heM' hD' U' (φ q) (l.map φ) (J v) =
      J (scalarDirichletWalkTLinear hM hR hme heM hD U q l v) := by
  unfold scalarDirichletWalkTLinear
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, List.length_map, ← List.map_reverse]
  rw [hF, list_prod_transport J (scalarDirichletTransposeFactor hM hR hme heM hD U)
    (scalarDirichletTransposeFactor hM' hR' hme heM' hD' U') φ l.reverse
    (fun c hc => hE c (List.mem_reverse.1 hc)), map_smul]

end WalkTerm

section Differences

open LatticePaths

/-- The difference `𝒟' ∈ {1, D_μ, D^*_μ}` with the direction `σ(μ)`. -/
def permSel (σ : Equiv.Perm (Fin 4)) (𝒟' : Option (Bool × Fin 4)) : Option (Bool × Fin 4) := 𝒟'.map (Prod.map id σ)

/-- **The differences `𝒟' ∈ {1, D_μ, D^*_μ}` at matching sites** read the configuration and the argument on the unit
boxes. -/
lemma diffSel_agreeP {N : ℕ} {σ : Equiv.Perm (Fin 4)} {S S' : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {U' : Config N (SequenceAverages.N0 S')} {z : Site (SequenceAverages.N0 S)} {z' : Site (SequenceAverages.N0 S')}
    (hU : AgreeP σ U U' z z' 1) {f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
    {f' : Site (SequenceAverages.N0 S') → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → f' (ofs z' (v ∘ σ.symm)) = f (ofs z v)) (𝒟' : Option (Bool × Fin 4)) :
    WalkFamilies.diffSel U' (permSel σ 𝒟') f' z' = WalkFamilies.diffSel U 𝒟' f z := by
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| ≤ 1 := fun i => by simp
  have hz : (0 : Fin 4 → ℤ) ∘ σ.symm = 0 := rfl
  have hf0 : f' z' = f z := by have := hf 0 h0; rwa [hz, ofs_zero, ofs_zero] at this
  rcases 𝒟' with _ | ⟨_ | _, μ⟩
  · exact hf0
  · have hp : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
    have hU0 : U' (σ μ) z' = U μ z := by have := hU 0 (fun i => by simp) μ; rwa [hz, ofs_zero, ofs_zero] at this
    have h1 := hf _ hp
    rw [single_comp_symm] at h1
    show Dfw 1 U' (σ μ) f' z' = Dfw 1 U μ f z
    simp only [Dfw]
    rw [add_unit_eq_ofs z μ, add_unit_eq_ofs z' (σ μ), hU0, hf0, h1]
  · have hm : ∀ i, |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
    have h1 := hf _ hm
    have h2 := hU _ (fun i => by have := hm i; omega) μ
    rw [single_comp_symm] at h1 h2
    show Dbw 1 U' (σ μ) f' z' = Dbw 1 U μ f z
    simp only [Dbw, Config.val, Bool.false_eq_true, ite_false]
    rw [sub_unit_eq_ofs z μ, sub_unit_eq_ofs z' (σ μ), h2, hf0, h1]

end Differences

section WalkTermArg

open SmallFieldDecay CompressedInverse

/-- **The transposed walk term reads its argument through the cut-off of its first cube.** -/
lemma walkTLinear_congr {N : ℕ} [NeZero N] {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD)
    (U : Config N (SequenceAverages.N0 T)) (q : (WalkBridge.toScales T hM hR).Idx)
    (l : List (WalkBridge.toScales T hM hR).Idx) {g g₂ : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ}
    (h : hCDir (N := N) T hM hR hD q g = hCDir (N := N) T hM hR hD q g₂) :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l g = scalarDirichletWalkTLinear hM hR hme heM hD U q l g₂ := by
  unfold scalarDirichletWalkTLinear
  simp only [LinearMap.smul_apply, mul_apply_eq_comp]
  rw [h]

end WalkTermArg

section Invertibility

open SmallFieldDecay CompressedInverse

/-- **The compressed kernels of intertwined operators are invertible together**: a linear map which commutes with the
projections, intertwines the compressions, and maps the range of `Π` bijectively onto that of `Π'` carries the
invertibility of `ΠTΠ + 1 - Π` to `Π'T'Π' + 1 - Π'`. -/
theorem ckern_isUnit_transfer {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] {P T : Module.End ℂ V} {P' T' : Module.End ℂ V'} (J : V →ₗ[ℂ] V')
    (hP : ∀ v, P (P v) = P v) (hP' : ∀ v, P' (P' v) = P' v) (hK : IsUnit (ckern P T))
    (hJT : ∀ v, P' (T' (J (P v))) = J (P (T (P v))))
    (hsurj : ∀ w, P' w = w → ∃ u, P u = u ∧ J u = w) (hinj : ∀ u, P u = u → J u = 0 → u = 0) :
    IsUnit (ckern P' T') := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h1 : P' (T' (P' w)) = 0 := by rw [← P_ckern hP', hw, map_zero]
  have h2 : w = P' w := by
    have := hw
    rw [ckern_apply, h1, zero_add, sub_eq_zero] at this
    exact this
  obtain ⟨u, hu, rfl⟩ := hsurj w h2.symm
  have h3 : J (P (T (P u))) = 0 := by
    calc J (P (T (P u))) = P' (T' (J (P u))) := (hJT u).symm
      _ = P' (T' (P' (J u))) := by rw [hu, ← h2]
      _ = 0 := h1
  have h4 : P (T (P u)) = 0 := hinj _ (hP _) h3
  have hK' : ckern P T u = 0 := by rw [ckern_apply, h4, hu, sub_self, add_zero]
  have hinjK := ((Module.End.isUnit_iff (ckern P T)).1 hK).1
  rw [hinjK (show ckern P T u = ckern P T 0 by rw [hK', map_zero]), map_zero]

variable {T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **A grid map carries the invertibility of the compressed kernels on a set** `B ⊆ X` mapped onto `B'`, for
operators agreeing at the sites of `B` and their images. -/
theorem GridMap.ckern_isUnit_map {N : ℕ} (τ : GridMap T T' n X) {B : Set (Site (SequenceAverages.N0 T))}
    {B' : Set (Site (SequenceAverages.N0 T'))} (hBX : B ⊆ X) (hBmap : ∀ x ∈ B, τ.map x ∈ B')
    (hB' : ∀ y ∈ B', ∃ x ∈ B, τ.map x = y)
    {Top : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {Top' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (hpt : ∀ x ∈ B, ∀ v, Top' (τ.transportL B (piD B v)) (τ.map x) = Top (piD B v) x)
    (hK : IsUnit (ckern (piD B) Top)) : IsUnit (ckern (piD B') Top') := by
  have hoff : ∀ (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 T')),
      y ∉ B' → τ.transportL B f y = 0 := fun f y hy =>
    τ.transportL_nmem f fun ⟨x, ⟨hxB, _⟩, hxy⟩ => hy (hxy ▸ hBmap x hxB)
  refine ckern_isUnit_transfer (τ.transportL B) (piD_idem B) (piD_idem B') hK (fun v => ?_) (fun w hw => ?_)
    (fun u hu h0 => ?_)
  · funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hB' y hy
      rw [hpt x hx v, τ.transportL_map_mem _ (hBX hx) hx, piD_apply, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact (hoff _ y hy).symm
  · refine ⟨piD B (fun z => w (τ.map z)), piD_idem B _, funext fun y => ?_⟩
    by_cases hy : y ∈ B'
    · obtain ⟨x, hx, rfl⟩ := hB' y hy
      rw [τ.transportL_map_mem _ (hBX hx) hx, piD_apply, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · rw [hoff _ y hy, ← hw, piD_apply, ite_eq_right_of_eq_false _ _ (eq_false hy)]
  · funext z
    by_cases hz : z ∈ B
    · have := congrFun h0 (τ.map z)
      rwa [τ.transportL_map_mem _ (hBX hz) hz] at this
    · rw [← hu, piD_apply, ite_eq_right_of_eq_false _ _ (eq_false hz)]
      rfl

end Invertibility

section InvertibilityConverse

open SmallFieldDecay CompressedInverse

/-- The compressed inverse of a non-invertible kernel vanishes. -/
lemma cinv_of_not_isUnit {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : Module.End ℂ V}
    (h : ¬ IsUnit (ckern P T)) : cinv P T = 0 := by
  unfold cinv
  rw [Ring.inverse_non_unit _ h, mul_zero]

/-- **The converse transfer**: invertibility of the second compressed kernel gives that of the first. -/
theorem ckern_isUnit_transfer_rev {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V] {P T : Module.End ℂ V} {P' T' : Module.End ℂ V'} (J : V →ₗ[ℂ] V')
    (hP : ∀ v, P (P v) = P v) (hK' : IsUnit (ckern P' T')) (hJP : ∀ v, J (P v) = P' (J v))
    (hJT : ∀ v, P' (T' (J (P v))) = J (P (T (P v)))) (hinj : ∀ u, P u = u → J u = 0 → u = 0) :
    IsUnit (ckern P T) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h1 : P (T (P u)) = 0 := by rw [← P_ckern hP, hu, map_zero]
  have h2 : u = P u := by
    have := hu
    rw [ckern_apply, h1, zero_add, sub_eq_zero] at this
    exact this
  have hJu : P' (J u) = J u := by rw [← hJP, ← h2]
  have h3 : ckern P' T' (J u) = 0 := by
    rw [ckern_apply, hJu, sub_self, add_zero]
    calc P' (T' (J u)) = P' (T' (J (P u))) := by rw [← h2]
      _ = J (P (T (P u))) := hJT u
      _ = 0 := by rw [h1, map_zero]
  have hinjK := ((Module.End.isUnit_iff (ckern P' T')).1 hK').1
  exact hinj u h2.symm (hinjK (show ckern P' T' (J u) = ckern P' T' 0 by rw [h3, map_zero]))

variable {T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The converse of `GridMap.ckern_isUnit_map`.** -/
theorem GridMap.ckern_isUnit_map_rev {N : ℕ} (τ : GridMap T T' n X) {B : Set (Site (SequenceAverages.N0 T))}
    {B' : Set (Site (SequenceAverages.N0 T'))} (hBX : B ⊆ X) (hBmap : ∀ x ∈ B, τ.map x ∈ B')
    (hB' : ∀ y ∈ B', ∃ x ∈ B, τ.map x = y)
    {Top : Module.End ℂ (Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)}
    {Top' : Module.End ℂ (Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)}
    (hpt : ∀ x ∈ B, ∀ v, Top' (τ.transportL B (piD B v)) (τ.map x) = Top (piD B v) x)
    (hK' : IsUnit (ckern (piD B') Top')) : IsUnit (ckern (piD B) Top) := by
  have hoff : ∀ (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 T')),
      y ∉ B' → τ.transportL B f y = 0 := fun f y hy =>
    τ.transportL_nmem f fun ⟨x, ⟨hxB, _⟩, hxy⟩ => hy (hxy ▸ hBmap x hxB)
  refine ckern_isUnit_transfer_rev (τ.transportL B) (piD_idem B) hK' (fun v => ?_) (fun v => ?_)
    (fun u hu h0 => ?_)
  · funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hB' y hy
      rw [τ.transportL_map_mem _ (hBX hx) hx, τ.transportL_map_mem _ (hBX hx) hx, piD_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact hoff _ y hy
  · funext y
    rw [piD_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hB' y hy
      rw [hpt x hx v, τ.transportL_map_mem _ (hBX hx) hx, piD_apply, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    · exact (hoff _ y hy).symm
  · funext z
    by_cases hz : z ∈ B
    · have := congrFun h0 (τ.map z)
      rwa [τ.transportL_map_mem _ (hBX hz) hz] at this
    · rw [← hu, piD_apply, ite_eq_right_of_eq_false _ _ (eq_false hz)]
      rfl

end InvertibilityConverse

end GridMaps
end CoreLean
