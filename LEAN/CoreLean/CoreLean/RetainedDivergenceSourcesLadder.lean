module

public import CoreLean.CurrentExpansion
public import CoreLean.CubeGaugeArith
public import CoreLean.LatticePaths
public import CoreLean.Transports

@[expose] public section

/-! The comparison of the two transports around a translated path. -/

namespace CoreLean.WalkLocal

open LatticePaths Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private theorem retained_plaquette_Ad_bound (P : GLN) (Z : Mat) {δ : ℝ}
    (hP : ‖(P : Mat) - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) : ‖Ad P Z - Z‖ ≤ 4 * δ * ‖Z‖ := by
  have hInv := (CubeGaugeArith.norm_inv_sub_one_le (P : Mat) (hP.trans hδ)).2.1
  rw [Ring.inverse_unit] at hInv
  calc
    _ ≤ 2 * ‖(P : Mat) - 1‖ * ‖Z‖ * ‖(↑P⁻¹ : Mat)‖ := norm_Ad_sub_le _ _
    _ ≤ 2 * δ * ‖Z‖ * 2 := by have := (norm_nonneg _).trans hP; gcongr
    _ = _ := by ring

omit [NeZero N] in
private theorem retained_forward_square (V : Config N n) (μ ν : Fin 4) (z : Site n) :
    V μ z * V ν (z + unit n μ) = plaq V μ ν z * (V ν z * V μ (z + unit n ν)) := by
  rw [plaq_eq]
  group

omit [NeZero N] in
private theorem retained_backward_square (V : Config N n) (μ ν : Fin 4) (z : Site n) :
    V μ (z - unit n ν) = plaq V μ ν (z - unit n ν) *
      (V ν (z - unit n ν) * V μ z * (V ν (z - unit n ν + unit n μ))⁻¹) := by
  rw [plaq_eq, sub_add_cancel]
  group

private theorem retained_insert_plaquette_bound {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (B P C : GLN) (hP : ‖(P : Mat) - 1‖ ≤ δ)
    (hB : ∀ Z : Mat, ‖Ad B Z‖ ≤ 2 * ‖Z‖) (hC : ∀ Z : Mat, ‖Ad C Z‖ ≤ 2 * ‖Z‖)
    (Z : Mat) : ‖Ad (B * (P * C)) Z - Ad (B * C) Z‖ ≤ 16 * δ * ‖Z‖ := by
  have hδ₀ := (norm_nonneg _).trans hP
  rw [Ad_mul, Ad_mul, Ad_mul, ← Ad_sub]
  calc
    _ ≤ 2 * ‖Ad P (Ad C Z) - Ad C Z‖ := hB _
    _ ≤ 2 * (4 * δ * ‖Ad C Z‖) := by gcongr; exact retained_plaquette_Ad_bound P _ hP hδ
    _ ≤ 2 * (4 * δ * (2 * ‖Z‖)) := by gcongr; exact hC _
    _ = _ := by ring

private def PathIn (R : Set (Site n)) (γ : List (Bond n)) : Prop :=
  ∀ b ∈ γ, b.site ∈ R ∧ b.plus ∈ R

omit [NeZero n] in
private theorem pathIn_cons {R : Set (Site n)} {b : Bond n} {γ : List (Bond n)} :
    PathIn R (b :: γ) ↔ (b.site ∈ R ∧ b.plus ∈ R) ∧ PathIn R γ := by
  simp only [PathIn, List.forall_mem_cons]
/-- Inserting the plaquettes one at a time uses only the transport bound on
the paths before and after each insertion. -/
theorem retained_shift_ladder_bound (V : Config N n) {R : Set (Site n)} {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hP : PlaqBound V R δ) {m : ℕ}
    (hT : ∀ γ : List (Bond n), (∀ b ∈ γ, b.site ∈ R ∧ b.plus ∈ R) →
      γ.length ≤ m → ∀ Z : Mat, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖)
    (μ : Fin 4) (γ : List (Bond n)) (z : Site n) (hγ : IsPath z γ)
    (hCorners : LadderIn R (unit n μ) γ) (hLen : γ.length + 2 ≤ m) (Z : Mat) :
    ‖Ad (V μ z * V.hol (γ.map (Bond.shift · (unit n μ)))) Z -
      Ad (V.hol γ * V μ (endpt z γ)) Z‖ ≤ 16 * δ * γ.length * ‖Z‖ := by
  let shift := fun (b : Bond n) => b.shift (unit n μ)
  have hBound (initial : List (Bond n)) (s : Site n) (tail : List (Bond n))
      (hPath : IsPath s tail) (hPre : PathIn R initial)
      (hLad : LadderIn R (unit n μ) tail) (hL : initial.length + tail.length + 2 ≤ m) :
      ‖Ad (V.hol initial * (V μ s * V.hol (tail.map shift))) Z -
        Ad (V.hol initial * (V.hol tail * V μ (endpt s tail))) Z‖ ≤ 16 * δ * tail.length * ‖Z‖ := by
    induction tail generalizing initial s with
    | nil => simp [endpt]
    | cons b tail ih =>
      obtain ⟨hbs, hTail⟩ := hPath
      subst s
      obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := hLad b List.mem_cons_self
      have hTailLad : LadderIn R (unit n μ) tail := fun a ha => hLad a (List.mem_cons_of_mem _ ha)
      have hShift : PathIn R (tail.map shift) := by
        intro a ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        exact ⟨(hTailLad a' ha').2.2.1, by simpa only [shift, Bond.shift_plus] using (hTailLad a' ha').2.2.2⟩
      have hPre' : PathIn R (initial ++ [b]) := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hPre a ha
        · simpa only [List.mem_singleton.mp ha] using And.intro hb₀ hb₁
      have hL' : (initial ++ [b]).length + tail.length + 2 ≤ m := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hL ⊢
        omega
      have hTailNorm := ih (initial ++ [b]) b.plus hTail hPre' hTailLad hL'
      simp only [hol_append, LatticePaths.hol_cons, hol_nil, mul_one] at hTailNorm
      let A := V.hol initial
      let T := V.hol (tail.map shift)
      let W := V.val b
      let left := A * (V μ b.site * (V.val (shift b) * T))
      let middle := (A * W) * (V μ b.plus * T)
      let right := (A * W) * (V.hol tail * V μ (endpt b.plus tail))
      have hStep : ‖Ad left Z - Ad middle Z‖ ≤ 16 * δ * ‖Z‖ := by
        obtain ⟨x, ν, p⟩ := b
        cases p
        · let x' := x - unit n ν
          let b' : Bond n := ⟨x', ν, true⟩
          let c : Bond n := ⟨x, μ, true⟩
          have he : b'.plus = x := sub_add_cancel _ _
          have hCorners' : PlaqIn R μ ν x' := by
            refine ⟨hb₁, hb₃, ?_, ?_⟩
            · simpa only [x', sub_add_cancel] using hb₀
            · rw [add_right_comm, show x' + unit n ν = x from he]
              exact hb₂
          have hC : PathIn R (b' :: c :: shift ⟨x, ν, false⟩ :: tail.map shift) := by
            refine pathIn_cons.mpr ⟨⟨hb₁, he ▸ hb₀⟩, pathIn_cons.mpr ⟨⟨hb₀, hb₂⟩, pathIn_cons.mpr ⟨⟨hb₂, ?_⟩, hShift⟩⟩⟩
            simpa only [shift, Bond.shift_plus] using hb₃
          have hCsize : (b' :: c :: shift ⟨x, ν, false⟩ :: tail.map shift).length ≤ m := by
            simp only [List.length_cons, List.length_map] at hL ⊢
            omega
          let b₀ : Bond n := ⟨x, ν, false⟩
          have hPreSize : (initial ++ [b₀]).length ≤ m := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hL ⊢
            omega
          have ht := retained_insert_plaquette_bound hδ (V.hol (initial ++ [b₀]))
            (plaq V μ ν x') (V.hol (b' :: c :: shift b₀ :: tail.map shift))
            (plaqBound_all hδ₀ hP _ _ _ hCorners') (hT (initial ++ [b₀]) hPre' hPreSize)
            (hT (b' :: c :: shift b₀ :: tail.map shift) hC hCsize) Z
          have hMul : V.val b' = W⁻¹ := rfl
          have hSq : V μ x' = plaq V μ ν x' *
              (W⁻¹ * V μ x * V.val (shift ⟨x, ν, false⟩)) := by
            change V μ x' = plaq V μ ν x' * (V ν x' * V μ x * (V ν (x + unit n μ - unit n ν))⁻¹)
            rw [show x + unit n μ - unit n ν = x' + unit n μ by dsimp only [x']; abel]
            exact retained_backward_square V μ ν x
          have e₁ : V.hol (initial ++ [b₀]) *
              (plaq V μ ν x' * V.hol (b' :: c :: shift b₀ :: tail.map shift)) = middle := by
            simp only [middle, hol_append, LatticePaths.hol_cons, hol_nil, mul_one, hMul]
            change (A * W) * (plaq V μ ν x' * (W⁻¹ * (V μ x * (V.val (shift ⟨x, ν, false⟩) * T)))) =
              (A * W) * (V μ x' * T)
            simp only [hSq, mul_assoc]
          have e₂ : V.hol (initial ++ [b₀]) *
              V.hol (b' :: c :: shift b₀ :: tail.map shift) = left := by
            simp only [left, hol_append, LatticePaths.hol_cons, hol_nil, mul_one, hMul]
            change (A * W) * (W⁻¹ * (V μ x * (V.val (shift ⟨x, ν, false⟩) * T))) = _
            group
          rw [e₁, e₂, norm_sub_rev] at ht
          exact ht
        · let c : Bond n := ⟨x + unit n ν, μ, true⟩
          have hCorners' : PlaqIn R μ ν x := ⟨hb₀, hb₂, hb₁, by rw [add_right_comm]; exact hb₃⟩
          have hC : PathIn R (⟨x, ν, true⟩ :: c :: tail.map shift) :=
            pathIn_cons.mpr ⟨⟨hb₀, hb₁⟩, pathIn_cons.mpr ⟨⟨hb₁, hb₃⟩, hShift⟩⟩
          have hCsize : ((⟨x, ν, true⟩ : Bond n) :: c :: tail.map shift).length ≤ m := by
            simp only [List.length_cons, List.length_map] at hL ⊢
            omega
          have hPreSize : initial.length ≤ m := by omega
          have ht := retained_insert_plaquette_bound hδ A (plaq V μ ν x)
            (V.hol (⟨x, ν, true⟩ :: c :: tail.map shift))
            (plaqBound_all hδ₀ hP _ _ _ hCorners') (hT _ hPre hPreSize) (hT _ hC hCsize) Z
          have e₁ : A * (plaq V μ ν x * V.hol (⟨x, ν, true⟩ :: c :: tail.map shift)) = left := by
            change A * (plaq V μ ν x * (V ν x * (V μ (x + unit n ν) * T))) =
              A * (V μ x * (V ν (x + unit n μ) * T))
            simp only [← mul_assoc, retained_forward_square V μ ν x]
          have e₂ : A * V.hol (⟨x, ν, true⟩ :: c :: tail.map shift) = middle := by
            simp only [middle, LatticePaths.hol_cons, A, T, ← mul_assoc]
            rfl
          rwa [e₁, e₂] at ht
      have hSplit : Ad left Z - Ad right Z = (Ad left Z - Ad middle Z) + (Ad middle Z - Ad right Z) := by abel
      have hTotal : ‖Ad left Z - Ad right Z‖ ≤ 16 * δ * ((b :: tail).length : ℝ) * ‖Z‖ := by
        rw [hSplit]
        have hi : ‖Ad middle Z - Ad right Z‖ ≤ 16 * δ * (tail.length : ℝ) * ‖Z‖ := hTailNorm
        exact (norm_add_le _ _).trans ((add_le_add hStep hi).trans_eq (by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring))
      simpa only [left, right, A, W, T, LatticePaths.hol_cons, List.map_cons, endpt, mul_assoc] using hTotal
  simpa only [hol_nil, one_mul] using hBound [] z γ hγ (by simp [PathIn]) hCorners (by simpa using hLen)

end

end CoreLean.WalkLocal
