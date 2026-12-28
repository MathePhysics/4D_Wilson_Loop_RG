module

public import CoreLean.OldTerms
public import CoreLean.DetBound
public import CoreLean.ParamTermCongr
public import CoreLean.DetTrace

@[expose] public section

/-!
# `lem:determinant-polymers`(iii): `Σ_b l_b(1, …, 1) = -2Σ_X E^d(X)`

At a quadruple admissible on the torus at which the family is an expansion of an operator `L`:

* `lb_one`: `l_b(1, …, 1)` is the trace of the diagonal entry `Z ↦ (L(Z1_b))(b)` on `𝔤^c` (every parameter `s_ι` is
  `1`, and the series is `L`), and when `L` preserves the `𝔤`-valued functions on `S` this is the real trace of the
  entry on `𝔤` (`trace_restrC`);
* `sum_lb_one`: `Σ_b l_b(1, …, 1) = Σ_X(-2E^d(X))`, the sum over all sets `X` of cells: by `eq:parameter-expansion`,
  `l_b(1, …, 1) = Σ_{σ ⊆ σ₀(b)} l_{b,σ}` (`parameter_expansion_open`), the term `l_{b,σ}` of the function `l_b` is that of
  `t ↦ l_b(t1_σ)` (`term_congr_on`), and every pair `(b, σ)` is counted once, in `X = k_b ∪ ⋃σ`, with `σ = σ(X, b)`.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
/-- At the parameters `1` every walk has the parameter `1`. -/
lemma cellParam_one_of (b : SequenceIndex.LBond S) (ω₀ : RWalk hD RW) :
    cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP Finset.univ fun _ => 1))
      ω₀ = 1 := by
  refine Finset.prod_eq_one fun c hc => ?_
  have hmem := (mem_cellsP.1 hc).1
  rw [paramCubes_eq hmn b] at hmem
  have hc0 : c ∈ sig0 hmn b := by
    simp only [sig0, Finset.mem_erase, Set.Finite.mem_toFinset]
    exact ⟨hmem.2, hmem.1⟩
  simp [extP, restrP, hc0]

omit [NeZero N] in
include hG in
/-- **`l_b(1, …, 1)` is the trace of the diagonal entry of the expanded operator.** -/
theorem lb_one {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E →L[ℂ] E} {Φ : Quad S N} {Lop : E →L[ℂ] E} (hexp : IsWalkExpansion K Φ Lop)
    (b : SequenceIndex.LBond S) (hTl : ∀ X ∈ G.lieC, entryAt Lop b X ∈ G.lieC) :
    lb hG hmn ω K b (extP hmn b (restrP Finset.univ fun _ => 1)) Φ =
      LinearMap.trace ℂ (VC hG) (restrC hG (entryAt Lop b) hTl : VC hG →ₗ[ℂ] VC hG) := by
  refine lb_eq_trace hG hmn ω K b _ Φ (entryAt Lop b) (fun Z => ?_) hTl
  rw [entryAt_apply]
  unfold Lfun
  simp only [cellParam_one_of hmn b, one_smul]
  rw [(hexp _).tsum_eq]

omit [NeZero N] in
/-- `σ(X, b)` of `X = k_b ∪ ⋃σ` is `σ`. -/
lemma sigX_insert (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) :
    sigX hmn (insert (kb m n b) (σ.map ⟨Subtype.val, Subtype.val_injective⟩)) b = σ := by
  ext c
  simp only [sigX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (h | ⟨c', hc', he⟩)
    · have := c.2
      simp only [sig0, Finset.mem_erase] at this
      exact absurd h this.1
    · rwa [← Subtype.ext he]
  · intro hc
    exact Or.inr ⟨c, hc, rfl⟩

omit [NeZero N] in
/-- `X = k_b ∪ ⋃σ(X, b)` for a set `X` of cells containing `k_b`. -/
lemma insert_sigX {X : Finset Torus} (hX : ∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (b : SequenceIndex.LBond S) (hb : kb m n b ∈ X) :
    insert (kb m n b) ((sigX hmn X b).map ⟨Subtype.val, Subtype.val_injective⟩) = X := by
  ext c
  simp only [Finset.mem_insert, Finset.mem_map, sigX, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨c', hc', rfl⟩)
    · exact hb
    · exact hc'
  · intro hc
    by_cases hck : c = kb m n b
    · exact Or.inl hck
    · have hc0 : c ∈ sig0 hmn b := by
        simp only [sig0, Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨hck, hX c hc⟩
      exact Or.inr ⟨⟨c, hc0⟩, hc, rfl⟩

omit [NeZero N] in
/-- **The pairs `(b, σ)` and the pairs `(X, b)` with `k_b ∈ X`**: a sum over the bonds and the sets of cells of
`σ₀(b)` is a sum over the sets `X` of cells and the bonds with `k_b ∈ X`. -/
lemma sum_pairs (Sset : Finset (SequenceIndex.LBond S)) (g : ∀ b : SequenceIndex.LBond S, Finset (Pb hmn b) → ℂ) :
    ∑ b ∈ Sset, ∑ σ ∈ (Finset.univ : Finset (Pb hmn b)).powerset, g b σ =
      ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset,
        ∑ b ∈ Sset.filter (fun b => kb m n b ∈ X), g b (sigX hmn X b) := by
  set latF := (lat_piSide_finite (S := S) hmn).toFinset
  rw [Finset.sum_comm' (t' := Sset) (s' := fun b => latF.powerset.filter fun X => kb m n b ∈ X)
    (fun X b => by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      tauto)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hkL : kb m n b ∈ latF := (Set.Finite.mem_toFinset _).2 (kb_spec m n b).1
  refine Finset.sum_bij' (fun σ _ => insert (kb m n b) (σ.map ⟨Subtype.val, Subtype.val_injective⟩))
    (fun X _ => sigX hmn X b) (fun σ _ => ?_) (fun X _ => Finset.mem_powerset.2 (Finset.subset_univ _))
    (fun σ _ => sigX_insert hmn b σ) (fun X hX => ?_) (fun σ _ => by rw [sigX_insert])
  · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c hc => ?_, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hkL
    · obtain ⟨c', -, rfl⟩ := Finset.mem_map.1 hc
      have := c'.2
      simp only [sig0, Finset.mem_erase] at this
      exact this.2
  · obtain ⟨hXp, hXk⟩ := Finset.mem_filter.1 hX
    exact insert_sigX hmn (fun c hc => (Set.Finite.mem_toFinset _).1 (Finset.mem_powerset.1 hXp hc)) b hXk

include hG in
/-- **`Σ_b l_b(1, …, 1) = Σ_X(-2E^d(X))`**, the sum over all sets `X` of cells, at a quadruple admissible on the
torus. -/
theorem sum_lb_one (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S))
    {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 Set.univ Φ) :
    ∑ b ∈ Sset, lb hG hmn ω K b (extP hmn b (restrP Finset.univ fun _ => 1)) Φ =
      ∑ X ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset, -2 * Ed hG hmn ω K Sset X Φ := by
  have hκp : 0 ≤ κ₁ + 1 := by linarith
  have hlt : Real.exp κ₁ < Real.exp (κ₁ + 1) := Real.exp_lt_exp.2 (by linarith)
  have h1R : 1 < Real.exp κ₁ := by have := Real.add_one_le_exp κ₁; linarith
  have hΦY : ∀ b (σ : Finset (Pb hmn b)), Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) Φ :=
    fun _ _ => hΦ.mono (Set.subset_univ _)
  have hYu : ∀ b (σ : Finset (Pb hmn b)), Ysig hmn b σ ⊆ Set.univ := fun _ _ => Set.subset_univ _
  have hana : ∀ b (σ : Finset (Pb hmn b)) (p : Pb hmn b → ℂ), (∀ i, ‖p i‖ < Real.exp (κ₁ + 1)) →
      AnalyticAt ℂ (fbS hG hmn ω K b σ Φ) p := fun b σ p hp =>
    fbS_analyticAt hG hmn h4L hMw hn hRM hK hδ b σ hκp hδM (hYu b σ) (hΦY b σ) hp
  -- the expansion of each `l_b`
  have hexp : ∀ b ∈ Sset, lb hG hmn ω K b (extP hmn b (restrP Finset.univ fun _ => 1)) Φ =
      ∑ σ ∈ (Finset.univ : Finset (Pb hmn b)).powerset,
        term (Finset.univ : Finset (Pb hmn b)).toList σ (fbS hG hmn ω K b σ Φ) 0 := by
    intro b _
    have h := (parameter_expansion_open (Finset.univ : Finset (Pb hmn b)).toList (Finset.nodup_toList _)
      (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) hκ (fbS hG hmn ω K b Finset.univ Φ)
      (fun p hp => hana b Finset.univ p fun i => (hp i).trans hlt)
      (fun p hp => norm_lb_le hG hmn h4L hMw hn hsep hRM hK hδ hKlie b Finset.univ p hκp hδM
        (fun i => ((hp i).trans hlt).le) (hYu b Finset.univ) (hΦY b Finset.univ))).1
    rw [show lb hG hmn ω K b (extP hmn b (restrP Finset.univ fun _ => 1)) Φ =
      fbS hG hmn ω K b Finset.univ Φ (fun _ => 1) from rfl, h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine term_congr_on _ σ h1R (fun p hp => hana b _ p fun i => (hp i).trans hlt)
      (fun p hp => hana b _ p fun i => (hp i).trans hlt) (fun p _ hV => ?_)
    have hr : restrP σ p = restrP Finset.univ p := by
      funext i
      by_cases hi : i ∈ σ
      · simp [restrP, hi]
      · simp [restrP, hi, hV i hi]
    show lb hG hmn ω K b (extP hmn b (restrP Finset.univ p)) Φ = lb hG hmn ω K b (extP hmn b (restrP σ p)) Φ
    rw [hr]
  rw [Finset.sum_congr rfl hexp, sum_pairs hmn Sset
    (fun b σ => term (Finset.univ : Finset (Pb hmn b)).toList σ (fbS hG hmn ω K b σ Φ) 0)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Ed]
  ring

end WalkFamilies

end CoreLean
