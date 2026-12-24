/-
The agreement of the operators of a local sequence with those of the given one at the sites where the domains agree
(BALABAN_CORE.tex, the remark "Agreement" after `def:walk-cubes`, and the step "the identity" of the proof of
`thm:walks`): `Δ'_𝖺` of the fine model (`DeltaS`, with the transports `W_𝐔` of the averages) is
`D^*_𝐔D_𝐔 + 𝒩`, and `𝒩` at a site `x` reads the scale of `x`, the block of `x` and the transports from its centre,
which are those of the scale of `x` (`DeltaS_eq`, `Ncon`). So where the two sequences give a site the same scale, the
two operators have the same value there, for every argument.

* `sc_local_eq` (the scales agree where the domains do);
* `Wf_local_eq` (the transports of a point depend on the sequence only through its scale);
* `DeltaS_local_eq`.
-/
module

public import CoreLean.WalkCubeSeq
public import CoreLean.SFScalar
public import CoreLean.SFAvgBridge

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds


variable {S : SeqDom} (D : LocalSpec S)

lemma N0_local : SequenceAverages.N0 (D.toSeqDom) = SequenceAverages.N0 S := rfl

/-- **The scales of the two sequences agree at a site where their domains agree.** -/
lemma sc_local_eq {x : Site (SequenceAverages.N0 S)} (h : ∀ n, S.ef x ∈ D.Ωl n ↔ S.ef x ∈ S.Ω n) :
    (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x := by
  unfold Blocks.DomSeq.sc
  have hp : (fun j => x ∈ (D.toSeqDom).toDomSeq.Ω j) = (fun j => x ∈ S.toDomSeq.Ω j) :=
    funext fun j => propext (h j)
  congr 1

/-- **The transports of a point depend on the sequence only through its scale.** -/
lemma Wf_local_eq {N : ℕ} (U : Config N (SequenceAverages.N0 S)) {y : Site (SequenceAverages.N0 S)}
    (h : (D.toSeqDom).toDomSeq.sc y = S.toDomSeq.sc y) (x : Site (SequenceAverages.N0 S)) :
    Wf D.toSeqDom U y x = Wf S U y x := by
  classical
  unfold Wf
  have key : ∀ j1 j2 (e : j1 = j2) (h1 : Blocks.InLat (D.toSeqDom).L j1 y) (h2 : Blocks.InLat S.L j2 y),
      Wlev D.toSeqDom U j1 y h1 x = Wlev S U j2 y h2 x := by
    intro j1 j2 e; subst e; intro _ _; rfl
  by_cases hl : Blocks.InLat S.L (S.toDomSeq.sc y) y
  · have hl' : Blocks.InLat (D.toSeqDom).L ((D.toSeqDom).toDomSeq.sc y) y := by rw [h]; exact hl
    have e3 : (if h : Blocks.InLat S.L (S.toDomSeq.sc y) y then Wlev S U (S.toDomSeq.sc y) y h x else 1) =
        Wlev S U (S.toDomSeq.sc y) y hl x := dif_pos hl
    exact (dif_pos hl').trans ((key _ _ h hl' hl).trans e3.symm)
  · have hl' : ¬ Blocks.InLat (D.toSeqDom).L ((D.toSeqDom).toDomSeq.sc y) y := by rw [h]; exact hl
    have e3 : (if h : Blocks.InLat S.L (S.toDomSeq.sc y) y then Wlev S U (S.toDomSeq.sc y) y h x else 1) = 1 :=
      dif_neg hl
    exact (dif_neg hl').trans e3.symm


/-- `𝒩` at a site written through the side `L`, the scale `j`, the block centre `b`, and the transports `w` from it. -/
def NconF {N n : ℕ} (L j : ℕ) (b : Site n) (w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) (x : Site n) : Matrix (Fin N) (Fin N) ℂ :=
  ((SequenceOperators.aseq 1 L j * ((L : ℝ) ^ (2 * j))⁻¹ : ℝ) : ℂ) • Ad (w x)⁻¹
    ((((DiscretePoincare.box 4 (L ^ j)).card : ℝ) : ℂ)⁻¹ •
      ∑ o ∈ DiscretePoincare.box 4 (L ^ j),
        Ad (w (fun ν => b ν + (((o ν : ℤ) - Blocks.half L j : ℤ) : ZMod n)))
          (f (fun ν => b ν + (((o ν : ℤ) - Blocks.half L j : ℤ) : ZMod n))))

lemma Ncon_eq_F {N n : ℕ} [NeZero n] (S1 : Blocks.DomSeq n) (W1 : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) (x : Site n) :
    Ncon S1 W1 f x = NconF S1.L (S1.sc x) (bc S1 x) (W1 (bc S1 x)) f x := by
  have h := sc_bc S1 x
  unfold Ncon avgW NconF phi
  rw [h]

/-- `𝒩` at a site depends on the sequence through the scale of the site and the transports from its block centre. -/
lemma Ncon_congr {N n : ℕ} [NeZero n] (S1 S2 : Blocks.DomSeq n) (hL : S1.L = S2.L)
    (W1 W2 : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : Site n → Matrix (Fin N) (Fin N) ℂ) (x : Site n)
    (hsc : S1.sc x = S2.sc x) (hW : ∀ z, W1 (bc S1 x) z = W2 (bc S2 x) z) :
    Ncon S1 W1 f x = Ncon S2 W2 f x := by
  have hb : bc S1 x = bc S2 x := by simp only [bc, hsc, hL]
  have hW' : W1 (bc S1 x) = W2 (bc S2 x) := funext hW
  rw [Ncon_eq_F, Ncon_eq_F, hW', hsc, hL, hb]
/-- **`Δ'_𝖺` of the fine model of the local sequence has the value of the given one at a site where the scales
agree**, for every argument. -/
theorem DeltaS_local_eq {N : ℕ} (U : Config N (SequenceAverages.N0 S)) (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 S)} (h : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x) :
    DeltaS (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) f x = DeltaS S.toDomSeq U (Wf S U) f x := by
  have e1 := congrFun (DeltaS_eq (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) f) x
  have e2 := congrFun (DeltaS_eq S.toDomSeq U (Wf S U) f) x
  refine e1.trans (Eq.trans ?_ e2.symm)
  simp only [Pi.add_apply]
  have hD : SequenceOperators.Ds1L a1 U (SequenceOperators.D0L a1 U f) x =
      SequenceOperators.Ds1L a1 U (SequenceOperators.D0L a1 U f) x := rfl
  have hN := Ncon_congr (N := N) (n := SequenceAverages.N0 S)
    ((D.toSeqDom).toDomSeq : Blocks.DomSeq (SequenceAverages.N0 S)) S.toDomSeq rfl (Wf D.toSeqDom U) (Wf S U) f x h
    (fun z => by
      have hb : bc ((D.toSeqDom).toDomSeq : Blocks.DomSeq (SequenceAverages.N0 S)) x = bc S.toDomSeq x := by
        simp only [bc, h]; rfl
      have hsc' : ((D.toSeqDom).toDomSeq : Blocks.DomSeq (SequenceAverages.N0 S)).sc (bc S.toDomSeq x) =
          S.toDomSeq.sc (bc S.toDomSeq x) :=
        (congrArg ((D.toSeqDom).toDomSeq : Blocks.DomSeq (SequenceAverages.N0 S)).sc hb.symm).trans
          ((sc_bc _ x).trans (h.trans (sc_bc S.toDomSeq x).symm))
      exact (congrArg (fun b => Wf D.toSeqDom U b z) hb).trans (Wf_local_eq D U hsc' z))
  exact congrArg₂ (· + ·) hD hN

end WalkLocal
end CoreLean

end
