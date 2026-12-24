module

public import CoreLean.SequenceIndex
public import CoreLean.Algebra

@[expose] public section

/-!
# Operators of data: the maps which send `𝔤^c`-valued data to `𝔤^c`-valued data (the definition)

The data of the core take their values in `𝔤^c` (the core's definition of data), and its operators of data map data
to data. Here the data are all the functions of the bonds with values in the matrices, and `PresLie G T` says that
`T` maps the `𝔤^c`-valued ones to `𝔤^c`-valued ones. This class contains the identity and is closed under scalar
multiples, composition and products along lists (`presLie_foldr`); the restrictions and the integrals over a parameter
are in `PresLie`.
-/


noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "E" => (LBond S → Mat)

/-- **An operator of data**: it maps `𝔤^c`-valued data to `𝔤^c`-valued data. -/
def PresLie (G : GaugeGroup N) (T : E →L[ℂ] E) : Prop :=
  ∀ f : E, (∀ c, f c ∈ G.lieC) → ∀ c, T f c ∈ G.lieC

lemma presLie_id : PresLie (S := S) G (ContinuousLinearMap.id ℂ E) := fun _ hf => hf

lemma presLie_comp {T T' : E →L[ℂ] E} (hT : PresLie G T) (hT' : PresLie G T') : PresLie G (T.comp T') :=
  fun f hf => hT _ (hT' f hf)

lemma presLie_smul (hG : G.LieInput) {T : E →L[ℂ] E} (hT : PresLie G T) (a : ℂ) : PresLie G (a • T) :=
  fun f hf c => (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem a ((G.mem_lieCSubmodule hG).2 (hT f hf c)))

lemma presLie_neg (hG : G.LieInput) {T : E →L[ℂ] E} (hT : PresLie G T) : PresLie G (-T) := by
  have h := presLie_smul hG hT (-1)
  rwa [neg_one_smul] at h

/-- The products along a list of operators of data are operators of data. -/
lemma presLie_foldr {ι : Type*} (F : ι → E →L[ℂ] E) (hF : ∀ i, PresLie G (F i)) (l : List ι) :
    PresLie G (l.foldr (fun i T => (F i).comp T) (ContinuousLinearMap.id ℂ E)) := by
  induction l with
  | nil => exact presLie_id
  | cons a l ih => exact presLie_comp (hF a) ih

end WalkFamilies

end CoreLean
