module

public import CoreLean.LAKCube2
public import CoreLean.LAKCube17
public import CoreLean.LADivMap
public import CoreLean.LASupMap
public import CoreLean.LAHolderMap

@[expose] public section

/-! # The bounds of the field of a cube under a grid map

BALABAN_CORE.tex, `lem:permuted-grid-maps`: "the grid map carries the cubes, the forms, and the norms". For a cube `□` and its image `□'`
the bounds `FieldBounds` of `𝓗` on `□^{∼4}` at `𝐔` are those of the carried field `𝓗'` on `□'^{∼4}` at the carried configuration: the
suprema of `𝓗` and of `∇_𝐔𝓗` by `sup1On_map`, `supGradOn_map`, and the Hölder number of `∇_𝐔𝓗` by `holderOn_map`, since `□^{∼4}` is a
union of cubes of an odd side.
* `fieldBounds_cube4_map`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes SequenceOperators PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The bounds of the field on `□^{∼4}` are carried to the image cube** (see the module documentation). -/
theorem fieldBounds_cube4_map (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
    (hdeep : ∀ x ∈ fineSet G.T (cube4 G.S G.n k), ∀ μ, x + CoreLean.unit _ μ ∈ G.X)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ x, x ∈ fineSet G.T (cube4 G.S G.n k) → U' (G.τ.σ μ) (G.τ.map x) = U μ x)
    {H : Form1 N (SequenceAverages.N0 G.T)} {H' : Form1 N (SequenceAverages.N0 G.T')}
    (hH : ∀ ν x, x ∈ fineSet G.T (cube4 G.S G.n k) → H' (G.τ.σ ν) (G.τ.map x) = H ν x ∧
      ∀ μ, H' (G.τ.σ ν) (G.τ.map (x + CoreLean.unit _ μ)) = H ν (x + CoreLean.unit _ μ))
    {β h : ℝ} (hF : FieldBounds G.S (cube4 G.S G.n k) G.n U β h H) :
    FieldBounds G.S' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) G.n U' β h H' := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hsp : sp G.S'.L G.S'.k G.n = sp G.S.L G.S.k G.n := by rw [G.hL, G.hk]
  obtain ⟨hWX0, hWW0⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  have hsub := cube4_sub_cube0 G.S hmk k
  -- the sites of `□^{∼4}`
  have hWX : fineSet G.T (cube4 G.S G.n k) ⊆ G.X := fun x hx => hWX0 (hsub hx)
  have hWW : G.τ.map '' fineSet G.T (cube4 G.S G.n k) =
      fineSet G.T' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
    refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (cube4_site_map hmM hvd hdN hdN' h10 h10' k hd hkX (hWX hx)).2 hx
    · have hy0 : y ∈ G.T'.ef ⁻¹' cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := cube4_sub_cube0 G.S' hmk' _ hy
      rw [← hWW0] at hy0
      obtain ⟨x, hx, rfl⟩ := hy0
      exact ⟨x, (cube4_site_map hmM hvd hdN hdN' h10 h10' k hd hkX (hWX0 hx)).1 hy, rfl⟩
  have h60 := sixtyP_lt h10
  have h60' := sixtyP_lt' hmM h10'
  have hP1 : 1 ≤ G.S.L ^ (G.S.mM + G.n) := Nat.one_le_pow _ _ G.S.Lpos
  have hN7 : 7 ≤ SequenceAverages.N0 G.T := by omega
  have hN7' : 7 ≤ SequenceAverages.N0 G.T' := by omega
  have hPn := pow_succ_le_P (G := G)
  have hPn1 : G.S.L ^ G.n ≤ G.S.L ^ (G.n + 1) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNj : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T := by show 4 * (G.S.L ^ G.n + 2) < _; omega
  have hNj' : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T' := by show 4 * (G.S.L ^ G.n + 2) < _; omega
  refine ⟨?_, ?_, ?_⟩
  · have e : sup1On G.S' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) H' = sup1On G.S (cube4 G.S G.n k) H :=
      sup1On_map G.τ hN7 hN7' hWX hWW fun μ y hy => (hH μ y hy.1).1
    rw [hsp, e]; exact hF.sup
  · have e : supGradOn G.S' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) U' H' = supGradOn G.S (cube4 G.S G.n k) U H :=
      supGradOn_map G.τ hN7 hN7' hWX hWW G.a0_eq (fun μ y hy => hU μ y hy.1) fun ν y hy => (hH ν y hy).1
    rw [hsp, e]; exact hF.grad
  · -- `□^{∼4}` and `□'^{∼4}` as unions of cubes of an odd side
    have hU1 : IsCubeUnion G.T (piSide (S := G.T) G.S.mM G.n) (cube4 G.S G.n k) := by
      have hY : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (stepCube G.S G.n k) := by
        obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S G.n k
        rw [e]
        exact isCubeUnion_scaleCube G.S (gridSide_pos G.S G.S.mM G.n) y hy
      exact isCubeUnion_tildeIter G.S hY 4
    have hU1' : IsCubeUnion G.T' (piSide (S := G.T') G.S.mM G.n) (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
      have hY' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n) (stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
        obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)
        rw [e]
        exact isCubeUnion_scaleCube G.S' (gridSide_pos G.S' G.S'.mM G.n) y hy
      obtain ⟨C₀, hC₀, e₀⟩ := isCubeUnion_tildeIter G.S' hY' 4
      have hs : gridSide G.S' (G.S'.L ^ G.S'.mM) G.n = piSide (S := G.T') G.S.mM G.n := gridSide_eq_piSideT' hmM G.n
      refine ⟨C₀, by rw [← hs]; exact hC₀, ?_⟩
      show cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) = cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) C₀
      rw [← hs]
      exact e₀
    obtain ⟨C, hC, hCe⟩ := hU1
    obtain ⟨C', hC', hCe'⟩ := hU1'
    have hodd := piSide_odd (S := G.T) G.S.mM G.n
    have hodd' := piSide_odd (S := G.T') G.S.mM G.n
    have eL : 2 * (G.T'.L ^ (G.S.mM + G.n) / 2) + 1 = 2 * (G.T.L ^ (G.S.mM + G.n) / 2) + 1 := by
      rw [show G.T'.L = G.S.L from G.hL]
      rfl
    rw [eL] at hodd'
    rw [hodd] at hC hCe
    rw [hodd'] at hC' hCe'
    -- the gradients at the sites of `□^{∼4}`
    have hg : ∀ (q : Fin 4 × Fin 4) x, x ∈ fineSet G.T (cube4 G.S G.n k) →
        Transports.gradU (aC G.S') U' H' (Equiv.prodCongr G.τ.σ G.τ.σ q) (G.τ.map x) = Transports.gradU (aC G.S) U H q x := fun q x hx => by
      show (aC G.S')⁻¹ • (Ad (U' (G.τ.σ q.1) (G.τ.map x)) (H' (G.τ.σ q.2) (G.τ.map x + CoreLean.unit _ (G.τ.σ q.1))) -
        H' (G.τ.σ q.2) (G.τ.map x)) = (aC G.S)⁻¹ • (Ad (U q.1 x) (H q.2 (x + CoreLean.unit _ q.1)) - H q.2 x)
      rw [← G.map_add_unit (hWX hx) (hdeep x hx q.1), hU q.1 x hx, (hH q.2 x hx).1, (hH q.2 x hx).2 q.1,
        show aC G.S' = aC G.S from G.aC_eq]
    have e : holderGradOn G.S' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) G.n U' β H' =
        holderGradOn G.S (cube4 G.S G.n k) G.n U β H := by
      unfold holderGradOn
      have ht : ∀ {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))},
          (fun (q : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) =>
            pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y) =
          fun q x x' => True ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y := fun {S Y} => by
        funext q x x'; simp
      rw [ht, ht]
      rw [hCe] at hWX hWW hg hU ⊢
      rw [hCe'] at hWW ⊢
      exact holderOn_map G.τ (le_trans (by norm_num) hN7) (le_trans (by norm_num) hN7') G.hL hC hC' hWX hWW (fun q : Fin 4 × Fin 4 => squareOffsets q.1 q.2)
        (fun q => squareOffsets_nonempty q.1 q.2) (fun q => by simp [squareOffsets])
        (fun q => CoreLean.RetainedSmallField.squareOffsets_range q.1 q.2) (fun _ => True)
        (Equiv.prodCongr G.τ.σ G.τ.σ) (fun _ => Iff.rfl)
        (fun q ν => offsets_perm G.τ.σ (squareOffsets_perm G.τ.σ q.1 q.2) _ _ ν) G.n hNj hNj' (fun μ y hy _ => hU μ y hy) β _ _ hg
    rw [hsp, e]; exact hF.holder

end WGrid
end GridMaps
end CoreLean

end
