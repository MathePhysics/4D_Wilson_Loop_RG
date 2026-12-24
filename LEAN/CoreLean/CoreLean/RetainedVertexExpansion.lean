module

public import CoreLean.RetainedVertexGeometry

@[expose] public section

/-! Finite sums of the admissible local commutators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

variable {V : Config N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ lam lap : Form0 N (SequenceAverages.N0 S)} {p A : Form1 N (SequenceAverages.N0 S)}
  {x : Site (SequenceAverages.N0 S)} {zeroth : Bool}

theorem RetainedVertexTerm.smul (c : ℂ) {v : Mat} {n : ℕ}
    (h : RetainedVertexTerm V K ψ p A lam lap x zeroth v n) :
    RetainedVertexTerm V K ψ p A lam lap x zeroth (c • v) n := by
  cases h with
  | ordinary u w i j k l y z P Q hw d =>
    rw [smul_smul]
    exact .ordinary u w i j k l y z P Q hw (c * d)
  | forwardCurvature i j z P Q hP hQ hzero d =>
    rw [smul_smul]
    exact .forwardCurvature i j z P Q hP hQ hzero (c * d)
  | transposeCurvature i j z P Q hP hQ hzero d =>
    rw [smul_smul]
    exact .transposeCurvature i j z P Q hP hQ hzero (c * d)

/-- A finite local expansion with an explicit bound on its number of commutators. -/
def RetainedVertexExpanded (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p A : Forms) (lam lap : Scalars)
    (x : Fine) (zeroth : Bool) (v : Mat) (n : ℕ) : Prop :=
  ∃ (T : List (Mat × ℕ)), (∀ t ∈ T, RetainedVertexTerm V K ψ p A lam lap x zeroth t.1 t.2) ∧
    (T.map Prod.fst).sum = v ∧ (T.map Prod.snd).sum ≤ n

namespace RetainedVertexExpanded

theorem zero : RetainedVertexExpanded V K ψ p A lam lap x zeroth 0 0 :=
  ⟨[], by simp, rfl, le_rfl⟩

theorem single {v : Mat} {n : ℕ}
    (h : RetainedVertexTerm V K ψ p A lam lap x zeroth v n) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth v n :=
  ⟨[(v, n)], by simpa using h, by simp, by simp⟩

theorem mono {v : Mat} {n m : ℕ}
    (h : RetainedVertexExpanded V K ψ p A lam lap x zeroth v n) (hn : n ≤ m) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth v m :=
  let ⟨T, hT, hv, hbound⟩ := h
  ⟨T, hT, hv, hbound.trans hn⟩

theorem add {v w : Mat} {n m : ℕ}
    (hv : RetainedVertexExpanded V K ψ p A lam lap x zeroth v n)
    (hw : RetainedVertexExpanded V K ψ p A lam lap x zeroth w m) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth (v + w) (n + m) := by
  obtain ⟨T, hT, hTv, hn⟩ := hv
  obtain ⟨Q, hQ, hQw, hm⟩ := hw
  exact ⟨T ++ Q, fun t ht => (List.mem_append.mp ht).elim (hT t) (hQ t),
    by rw [List.map_append, List.sum_append, hTv, hQw],
    by rw [List.map_append, List.sum_append]; exact Nat.add_le_add hn hm⟩

theorem smul (c : ℂ) {v : Mat} {n : ℕ}
    (hv : RetainedVertexExpanded V K ψ p A lam lap x zeroth v n) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth (c • v) n := by
  obtain ⟨T, hT, hTv, hn⟩ := hv
  refine ⟨T.map (fun t => (c • t.1, t.2)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (hT s hs).smul c
  · rw [← hTv, List.map_map]
    clear hT hTv hn
    induction T with
    | nil => simp
    | cons a T ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, Function.comp_apply]
      exact congrArg (fun t => c • a.1 + t) ih
  · simpa only [List.map_map, Function.comp_def] using hn

theorem sub {v w : Mat} {n m : ℕ}
    (hv : RetainedVertexExpanded V K ψ p A lam lap x zeroth v n)
    (hw : RetainedVertexExpanded V K ψ p A lam lap x zeroth w m) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth (v - w) (n + m) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hv.add (hw.smul (-1))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Mat) (n : ℕ)
    (h : ∀ i ∈ s, RetainedVertexExpanded V K ψ p A lam lap x zeroth (f i) n) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth (∑ i ∈ s, f i) (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact RetainedVertexExpanded.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm (s.card * n)]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ordinary (u : RetainedVertexInputKind) (v : RetainedVertexFieldKind)
    (i j k l : Fin 4) (y z : Fine) (P : RetainedVertexPath x y) (Q : RetainedVertexPath x z)
    (h : RetainedVertexProduct zeroth u v) :
    RetainedVertexExpanded V K ψ p A lam lap x zeroth
      (brk (Ad (V.hol P.bonds) (retainedVertexInput K ψ p u i j y))
        (Ad (V.hol Q.bonds) (retainedVertexField V A lam lap v k l z))) 1 := by
  simpa only [one_smul] using single
    (RetainedVertexTerm.ordinary (V := V) (K := K) (ψ := ψ) (p := p) (A := A) (lam := lam)
      (lap := lap) u v i j k l y z P Q h 1)

end RetainedVertexExpanded

end

end CoreLean.WalkLocal
