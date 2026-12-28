module

public import CoreLean.WilsonLoop.Core.BoundaryCut
public import CoreLean.WilsonLoop.Core.StepSupportSets
public import CoreLean.WilsonLoop.Core.StepBoundaryPart
public import CoreLean.WilsonLoop.Core.StepState

@[expose] public section

/-!
# The boundary terms and the relic terms of a density on the support of the label

Core, `def:label`, `def:other-terms`(ii), (iii): the domains of the boundary terms can leave the support `W` of the label, and their terms read the pairs on `X^♮ ∩ W`. A step
takes them as terms with the supports `X^♮ ∩ W` (`BoundaryFamily.cut`).

* `Label.Formation.ends_mem_support`: the bonds of the boundary fields have both ends in `W`.
* `TermAction.cut`: the action with the cut families; `boundaryPart_cut`, `relicPart_cut`: it has the same boundary part and the same relic part.
-/

open Set

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Blocks

variable {C : CubeSystem}

namespace Label

/-- The records of the bonds of `𝖲_i` are bonds of `T^{(i-1)}` with an end in `Ω_i`. -/
theorem Formation.exists_of_mem_boundaryBonds {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} {b : Fin 4 × Site C.size} (hb : b ∈ f.boundaryBonds i) :
    1 ≤ i ∧ i ≤ n ∧ ∃ (hi : i - 1 ≤ C.k) (b' : Fin 4 × Site (C.cellNum (i - 1))), b' ∈ C.bondsMeeting (i - 1) hi (ℓ.Ω i) ∧ C.fineBond (i - 1) hi b' = b := by
  induction f with
  | zero => exact absurd hb (Set.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    by_cases hi : i = n + 1
    · subst hi
      rw [Formation.boundaryBonds_step_self] at hb
      obtain ⟨b', h1, h2⟩ := ((ℓ.step σ hLR).boundaryBonds_subset_starBonds (Nat.succ_pos n) hk hb).1
      exact ⟨Nat.succ_pos n, le_rfl, _, b', h1, h2⟩
    · rw [Formation.boundaryBonds_step_of_ne f hk σ hLR hi] at hb
      obtain ⟨h1, h2, h3⟩ := ih hb
      rw [step_Ω_of_ne σ hLR hi]
      exact ⟨h1, h2.trans n.le_succ, h3⟩
  | @operation n ℓ f ρ hLR ih =>
    obtain ⟨h1, h2, h3, b', h4, h5⟩ := ih hb.1
    refine ⟨h1, h2, h3, b', ?_, h5⟩
    exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 h4).imp (fun h => ℓ.Ω_subset_rLabel_Ω (ρ := ρ) (hLR := hLR) _ h) fun h => ℓ.Ω_subset_rLabel_Ω (ρ := ρ) (hLR := hLR) _ h)

/-- A site at the distance at most `L^{i-1}` from `Ω_i` lies in the support. -/
theorem mem_support_of_near_Ω {n : ℕ} (ℓ : Label C n) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {x y : Site C.size} (hy : y ∈ ℓ.Ω i) (hxy : dinf x y ≤ C.L ^ (i - 1)) :
    x ∈ ℓ.support := by
  have hpos : ∀ m : ℕ, 0 < C.L ^ m := fun m => pow_pos C.L_pos m
  rcases Nat.lt_or_ge 1 i with h | h
  · refine ℓ.Ω_one_subset_support (hi.trans hin) (ℓ.toDomainSeq.Ω_anti (show 1 ≤ i - 1 by omega) ?_)
    change x ∈ ℓ.Ω (i - 1)
    by_contra hx
    have h1 := ℓ.sep (i - 1) (by omega) (by omega) x (Finset.mem_compl.2 hx) y (by rwa [Nat.sub_add_cancel hi])
    have h2 : C.L ^ (i - 1) ≤ 27 * C.M * C.L ^ (i - 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
    omega
  · obtain rfl : i = 1 := le_antisymm h hi
    refine ℓ.mem_support_of_dinf_le hin hy (hxy.trans ?_)
    exact Nat.succ_le_of_lt (Nat.mul_pos (hpos _) C.L_pos)

/-- **The bonds of the boundary fields have both ends in the support of the label.** -/
theorem Formation.ends_mem_support {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} {b : Fin 4 × Site C.size} (hb : b ∈ f.boundaryBonds i) :
    b.2 ∈ ℓ.support ∧ b.2 + C.L ^ (i - 1) • unit _ b.1 ∈ ℓ.support := by
  obtain ⟨h1, h2, h3, b', h4, rfl⟩ := f.exists_of_mem_boundaryBonds hb
  have e1 : (C.cells (i - 1) h3).side = C.L ^ (i - 1) := C.cells_side (i - 1) h3
  have e2 : (C.fineBond (i - 1) h3 b').2 + C.L ^ (i - 1) • unit _ (C.fineBond (i - 1) h3 b').1 = (C.cells (i - 1) h3).centre (b'.2 + unit _ b'.1) := by
    refine Eq.trans ?_ (centre_add_unit_eq (C.cells (i - 1) h3) b'.2 b'.1).symm
    rw [e1]
    rfl
  have e3 : dinf ((C.cells (i - 1) h3).centre b'.2) ((C.cells (i - 1) h3).centre (b'.2 + unit _ b'.1)) ≤ C.L ^ (i - 1) :=
    ((C.cells (i - 1) h3).dinf_centre_add_unit_le b'.2 b'.1).trans_eq e1
  rw [e2]
  have e0 : ∀ q : Site C.size, dinf q q ≤ C.L ^ (i - 1) := fun q => by rw [dinf_self]; exact Nat.zero_le _
  rcases Scales.mem_bondsMeeting.1 h4 with h | h
  · exact ⟨ℓ.mem_support_of_near_Ω h1 h2 h (e0 _), ℓ.mem_support_of_near_Ω h1 h2 h ((dinf_comm _ _).trans_le e3)⟩
  · exact ⟨ℓ.mem_support_of_near_Ω h1 h2 h e3, ℓ.mem_support_of_near_Ω h1 h2 h (e0 _)⟩

end Label

/-! ### The action -/

namespace TermAction

variable {N : ℕ} {P : Type*} (T : TermAction N C P) (W : Finset (Site C.size))

/-- **The action with the boundary terms and the relic terms on the set `W`.** -/
def cut : TermAction N C P := { T with
  B := fun j hj => (T.B j hj).cut W
  relic := fun r hr => ⟨(T.relic r hr).cube, (T.relic r hr).term.cut W⟩ }

variable {T} {G : GaugeGroup N} {hG : G.LieInput} {a : ℂ} {n : ℕ} {ℓ : Label C n}

/-- A term at the pair of a configuration, at the rotation `1`. -/
theorem cut_ofCurrent {j : ℕ} {π : CubeGrid C.size} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} (hR : B.ReadsOn 𝒟 W) {X : Finset π.Idx} (hX : X ∈ 𝒟)
    (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : Fin j → Form1 N C.size) :
    (B.cut W) X (PairOn.ofCurrent a hG _ U) F p 1 h = B X (PairOn.ofCurrent a hG _ U) F p 1 h := by
  refine (hR.cut_iff hX (PairOn.ofCurrent a hG _ U) F p 1 h).2.trans (congrArg (fun r => B X (PairOn.ofCurrent a hG _ U) F p r h) ?_)
  exact funext fun x => ite_self _

/-- **The boundary part of the action is not changed.** -/
theorem boundaryPart_cut (hR : ∀ j : Fin n, (T.B (j + 1) (ℓ.succ_le_k j)).ReadsOn (ℓ.boundaryDomains j) W) (U : Config N C.size) (F : ScaleForms N C.size) (p : P)
    (h : ScaleForms N C.size) : (T.cut W).boundaryPart ℓ a hG U F p h = T.boundaryPart ℓ a hG U F p h :=
  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ hX => cut_ofCurrent W (hR j) hX U F p _

/-- **The relic part of the action is not changed.** -/
theorem relicPart_cut (hR : ∀ r (hr : r ∈ ℓ.relics), (T.relic r (ℓ.relic_scale_le_k hr)).term.ReadsOn {{(T.relic r (ℓ.relic_scale_le_k hr)).cube}} W) (U : Config N C.size)
    (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) : (T.cut W).relicPart ℓ a hG U F p h = T.relicPart ℓ a hG U F p h :=
  Finset.sum_congr rfl fun r _ => cut_ofCurrent W (hR r.1 r.2) rfl U F p _

end TermAction

end CoreLean.WilsonLoop

end
