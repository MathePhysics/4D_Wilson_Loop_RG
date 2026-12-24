module

public import CoreLean.LAIIF5
public import CoreLean.LAPermReal
public import CoreLean.LAPermCube3
public import CoreLean.LAMovedIn
public import CoreLean.LAIVReal
public import CoreLean.SS7b
public import CoreLean.SS7c

@[expose] public section

/-! # The direct part of an old term at a real pair and at its image

BALABAN_CORE.tex, `lem:permuted-grid-maps`, the constituents of the first kind: `𝖪_𝔠 = ∫₀¹ ∂_τ 𝐄(X, e^{ia₀(t + τζ)𝓗}q, z)|_{τ = 0} dt`.
The terms of the two families correspond at the real pairs only. At a real pair `q` and a `𝔤`-valued `𝓗` the moved pairs are real for
real `τ`, and the derivative at `0` of a function which is complex differentiable there is determined by its values at real `τ`; so the
two functions agree (`KDirect_grid_real`). Both are differentiable along the line `w ↦ 𝓗₁ + w𝓗₂` through the hermitian parts of a
`𝔤^c`-valued `𝓗`, so they agree at `w = i` (`eq_of_real_line`), the point `𝓗` (`KDirect_grid_line`).
* `term_line_differentiableAt`, `KDirect_grid_real`, `KDirect_grid_line`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices WalkFamilies SequenceAverages SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **A regular term is differentiable along the moved pairs** at a parameter near which these lie in its space. -/
theorem term_line_differentiableAt {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified)
    {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) (q : PairOn (N := N) S X) (A B : Form1 N (SequenceAverages.N0 S))
    (hmv : ∀ᶠ τ : ℂ in 𝓝 0, movedPair S hG q (A + τ • B) 0 ∈ pairSpace₂ Q j X α₀ α₁) :
    DifferentiableAt ℂ (fun τ : ℂ => T.E X (movedPair S hG q (A + τ • B) 0) z) 0 := by
  obtain ⟨O, -, hsub, h⟩ := T.holo X hX z hz
  have h𝔇 : ∀ {p : PairOn (N := N) S X}, p ∈ pairSpace₂ Q j X α₀ α₁ → p ∈ PairManifold S G X :=
    fun hp => pairSpace₂_manifold hComplex hp
  have h0 := hmv.self_of_nhds
  obtain ⟨F, hF, hev⟩ := h _ (h𝔇 h0) (hsub _ h0)
  have hc : DifferentiableAt ℂ (fun τ : ℂ => pairCoords S (movedPair S hG q (A + τ • B) 0)) 0 :=
    movedPair_coords_differentiableAt hG (fun _ : ℂ => q) (fun τ : ℂ => A + τ • B) (fun _ => 0) (differentiableAt_const _)
      (by fun_prop) (differentiableAt_const _)
  have h1 : DifferentiableAt ℂ (fun τ : ℂ => F (pairCoords S (movedPair S hG q (A + τ • B) 0))) 0 :=
    DifferentiableAt.comp (g := F) (0 : ℂ) hF.differentiableAt hc
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually hev, hmv] with τ hτ hm
  exact hτ _ (h𝔇 hm) rfl

/-- Two functions which are complex differentiable at `0` and agree at the real numbers near `0` have the same derivative there. -/
lemma deriv_eq_of_real {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) : deriv f 0 = deriv g 0 := by
  have h1 : HasDerivAt (fun t : ℝ => f t) (deriv f 0) 0 := HasDerivAt.comp_ofReal (z := (0 : ℝ)) (by simpa using hf.hasDerivAt)
  have h2 : HasDerivAt (fun t : ℝ => g t) (deriv g 0) 0 := HasDerivAt.comp_ofReal (z := (0 : ℝ)) (by simpa using hg.hasDerivAt)
  exact (h1.congr_of_eventuallyEq (h.mono fun _ ht => ht.symm)).unique h2

end RetainedSmallField

namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {G : WGrid} {N : ℕ} [NeZero N]

variable {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X)
  (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')

include hXX hXX' in
/-- **The direct parts agree at a real pair and a `𝔤`-valued field** (see the module documentation), for two families which
correspond at the real pairs of a set `PS` with images in `PS'`, and are differentiable along the moved pairs. -/
theorem KDirect_grid_real {GG : GaugeGroup N} (hG : GG.LieInput) {n : ℕ} (E : TermFamily (N := N) G.S)
    (E' : TermFamily (N := N) G.S') (z : Tor (ellT G.T.L G.T.mT)) (z' : Tor (ellT G.T'.L G.T'.mT))
    (PS : Set (PairOn (N := N) G.T X)) (PS' : Set (PairOn (N := N) G.T' X'))
    (hE : ∀ p : PairOn (N := N) G.T X, (∀ b, p.1 b ∈ GG.carrier) → (∀ b, p.2 b ∈ GG.lie) → p ∈ PS →
      pairPush hXX hXX' p ∈ PS' → E' X' (pairPush hXX hXX' p) z' = E X p z)
    (i : GIdx G.S n) (i' : GIdx G.S' n) (q : PairOn (N := N) G.T X) (hq₁ : ∀ b, q.1 b ∈ GG.carrier) (hq₂ : ∀ b, q.2 b ∈ GG.lie)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T')) (hHl : ∀ μ x, H μ x ∈ GG.lie)
    (hH : ∀ μ y, y ∈ SequenceOperators.bondsOf (fineSet G.T X) μ → H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hreg : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ofs x w ∈ G.X)
    (hζ : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) →
      zetaSite (S := G.S') i' (G.τ.map (ofs x w)) = zetaSite (S := G.S) i (ofs x w))
    (hmv : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ᶠ τ : ℂ in 𝓝 0,
      movedPair G.T hG q ((t : ℂ) • restrictH (S := G.T) X H + τ • zetaField G.T (zetaSite (S := G.S) i)
        (restrictH (S := G.T) X H)) 0 ∈ PS)
    (hmv' : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ᶠ τ : ℂ in 𝓝 0,
      movedPair G.T' hG (pairPush hXX hXX' q) ((t : ℂ) • restrictH (S := G.T') X' H' + τ • zetaField G.T'
        (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H')) 0 ∈ PS')
    (hd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℂ (fun τ : ℂ =>
      E X (movedPair G.S hG q ((t : ℂ) • restrictH (S := G.S) X H + τ • zetaField G.S (zetaSite (S := G.S) i)
        (restrictH (S := G.S) X H)) 0) z) 0)
    (hd' : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℂ (fun τ : ℂ =>
      E' X' (movedPair G.S' hG (pairPush hXX hXX' q) ((t : ℂ) • restrictH (S := G.S') X' H' + τ • zetaField G.S'
        (zetaSite (S := G.S') i') (restrictH (S := G.S') X' H')) 0) z') 0) :
    KDirect (S := G.S') hG E' z' i' (pairPush hXX hXX' q) H' = KDirect (S := G.S) hG E z i q H := by
  unfold KDirect
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  unfold directTerm
  -- the moved pairs correspond
  have hB : ∀ τ : ℂ, ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ∀ μ,
      ((t : ℂ) • restrictH (S := G.T') X' H' + τ • zetaField G.T' (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H'))
        (G.τ.σ μ) (G.τ.map (ofs x w)) = ((t : ℂ) • restrictH (S := G.T) X H + τ • zetaField G.T (zetaSite (S := G.S) i)
          (restrictH (S := G.T) X H)) μ (ofs x w) :=
    fun τ x hx w hw μ => by
      simp only [Pi.add_apply, Pi.smul_apply, zetaField]
      rw [restrictH_push hXX hXX' hH (hreg x hx w hw) μ, hζ x hx w hw]
      rfl
  have hres : ∀ μ x, restrictH (S := G.T) X H μ x ∈ GG.lie := fun μ x => by
    unfold restrictH formValue
    split_ifs
    · exact hHl _ _
    · simpa using GG.smul_mem_lie (hHl μ x) 0
  refine deriv_eq_of_real (hd' t ht) (hd t ht) ?_
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) := by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ))
  filter_upwards [hr.eventually (hmv t ht), hr.eventually (hmv' t ht)] with r h1 h2
  have e := movedPair_push hG hXX hXX' q _ _ fun x hx w hw => ⟨hreg x hx w hw, fun μ => hB r x hx w hw μ⟩
  show E' X' (movedPair G.T' hG (pairPush hXX hXX' q) ((t : ℂ) • restrictH (S := G.T') X' H' +
      (r : ℂ) • zetaField G.T' (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H')) 0) z' =
    E X (movedPair G.T hG q ((t : ℂ) • restrictH (S := G.T) X H +
      (r : ℂ) • zetaField G.T (zetaSite (S := G.S) i) (restrictH (S := G.T) X H)) 0) z
  rw [e] at h2 ⊢
  have hreal := movedPair_real G.T hG hq₁ hq₂ (A := (t : ℂ) • restrictH (S := G.T) X H +
    (r : ℂ) • zetaField G.T (zetaSite (S := G.S) i) (restrictH (S := G.T) X H)) fun μ x =>
      hG.add_mem _ (GG.smul_mem_lie (hres μ x) t) _ (GG.smul_mem_lie (GG.smul_mem_lie (hres μ x) _) r)
  exact hE _ hreal.1 hreal.2 h1 h2

include hXX hXX' in
/-- **The direct parts agree at a real pair and a `𝔤^c`-valued field** (see the module documentation). -/
theorem KDirect_grid_line {GG : GaugeGroup N} (hG : GG.LieInput) (hComplex : GG.carrier ≤ GG.complexified) {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'} {j n : ℕ}
    {α₀ α₁ E₀ κ E₀' κ' : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) (T' : RegularTerms Q' j α₀ α₁ E₀' κ')
    (hX : IsLocDomain G.S j X) (hX' : IsLocDomain G.S' j X') {z : Tor (ellT G.T.L G.T.mT)} {z' : Tor (ellT G.T'.L G.T'.mT)}
    (hz : z ∈ G.S.TL j ∩ X) (hz' : z' ∈ G.S'.TL j ∩ X')
    (hE : ∀ p : PairOn (N := N) G.T X, (∀ b, p.1 b ∈ GG.carrier) → (∀ b, p.2 b ∈ GG.lie) → p ∈ pairSpace₂ Q j X α₀ α₁ →
      pairPush hXX hXX' p ∈ pairSpace₂ Q' j X' α₀ α₁ → T'.E X' (pairPush hXX hXX' p) z' = T.E X p z)
    (i : GIdx G.S n) (i' : GIdx G.S' n) (q : PairOn (N := N) G.T X) (hq₁ : ∀ b, q.1 b ∈ GG.carrier) (hq₂ : ∀ b, q.2 b ∈ GG.lie)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T')) (hHl : ∀ μ x, H μ x ∈ GG.lieC)
    (hHl' : ∀ μ x, H' μ x ∈ GG.lieC)
    (hH : ∀ μ y, y ∈ SequenceOperators.bondsOf (fineSet G.T X) μ → H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hreg : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ofs x w ∈ G.X)
    (hζ : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) →
      zetaSite (S := G.S') i' (G.τ.map (ofs x w)) = zetaSite (S := G.S) i (ofs x w))
    (hmv : ∀ w : ℂ, ‖w‖ < 2 → KMoved hG Q j α₀ α₁ i q (fieldLine H w))
    (hmv' : ∀ w : ℂ, ‖w‖ < 2 → KMoved hG Q' j α₀ α₁ i' (pairPush hXX hXX' q) (fieldLine H' w))
    (hd : ∀ w : ℂ, ‖w‖ < 2 → DifferentiableAt ℂ (fun H => KDirect (S := G.S) hG T.E z i q (formProj hG H)) (fieldLine H w))
    (hd' : ∀ w : ℂ, ‖w‖ < 2 →
      DifferentiableAt ℂ (fun H => KDirect (S := G.S') hG T'.E z' i' (pairPush hXX hXX' q) (formProj hG H)) (fieldLine H' w)) :
    KDirect (S := G.S') hG T'.E z' i' (pairPush hXX hXX' q) H' = KDirect (S := G.S) hG T.E z i q H := by
  have hr : ∀ t : ℝ, ‖(t : ℂ)‖ < 2 →
      KDirect (S := G.S') hG T'.E z' i' (pairPush hXX hXX' q) (fieldLine H' t) = KDirect (S := G.S) hG T.E z i q (fieldLine H t) := by
    intro t ht2
    have hd1 := fun (s : ℝ) hs => term_line_differentiableAt hComplex T hX hz _ _ _ (hmv t ht2 s hs)
    have hd2 := fun (s : ℝ) hs => term_line_differentiableAt hComplex T' hX' hz' _ _ _ (hmv' t ht2 s hs)
    exact KDirect_grid_real hXX hXX' hG T.E T'.E z z' (pairSpace₂ Q j X α₀ α₁) (pairSpace₂ Q' j X' α₀ α₁) hE i i' q hq₁ hq₂
      (fieldLine H t) (fieldLine H' t) (fieldLine_real hG hHl t) (fun μ y hy => fieldLine_congr (hH μ y hy) _) hreg hζ
      (hmv t ht2) (hmv' t ht2) hd1 hd2
  have key := eq_of_real_line (E := ℂ) (F := ℂ)
    (fun w => KDirect (S := G.S') hG T'.E z' i' (pairPush hXX hXX' q) (formProj hG (fieldLine H' w)))
    (fun w => KDirect (S := G.S) hG T.E z i q (formProj hG (fieldLine H w))) id (by norm_num : (1 : ℝ) < 2)
    (analytic_line hd') (analytic_line hd)
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) two_pos) fun t ht =>
      (congrArg (fun H => KDirect (S := G.S') hG T'.E z' i' (pairPush hXX hXX' q) H)
        (formProj_of_mem hG fun μ x => GG.lie_subset_lieC (fieldLine_real hG hHl' t μ x))).trans
        ((hr t ((Complex.norm_real t).trans_lt (mem_ball_zero_iff.1 ht))).trans
          (congrArg (fun H => KDirect (S := G.S) hG T.E z i q H)
            (formProj_of_mem hG fun μ x => GG.lie_subset_lieC (fieldLine_real hG hHl t μ x))).symm))
  simp only [id] at key
  exact (congrArg (fun H => KDirect (S := G.S') hG T'.E z' i' (pairPush hXX hXX' q) H) ((congrArg (formProj hG) (fieldLine_I hG hHl')).trans (formProj_of_mem hG hHl'))).symm.trans
    (key.trans (congrArg (fun H => KDirect (S := G.S) hG T.E z i q H) ((congrArg (formProj hG) (fieldLine_I hG hHl)).trans (formProj_of_mem hG hHl))))

end WGrid
end GridMaps
end CoreLean
