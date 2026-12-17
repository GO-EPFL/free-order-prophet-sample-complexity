import FreeOrder.FullInfo.Oracle

namespace FreeOrder.FullInfo.Oracle
open Cert Cert.Large

def Done (p : Panel) (j : Kind) (b : Cube) (n : Nat) := search make p j b n = none

theorem pair {p : Panel} {j : Kind} {b : Cube} {n : Nat} {x : Cube}
    (h : (evalregion table j b).box = x)
    (hl : Done p j (split x (splitCoord j x)).1 n)
    (hr : Done p j (split x (splitCoord j x)).2 n) :
    Done p j b (n+1) := by
  rw [exactTable,region_eq] at h
  unfold Done at *
  rw [search]
  split
  · rfl
  · simp only [h,hl,hr]

def Same (x y : B) : Bool := x.lo == y.lo && x.hi == y.hi

theorem same_sound {x y : B} (h : Same x y = true) : x = y := by
  cases x; cases y; simp [Same] at h;exact B.mk.injEq _ _ _ _ |>.mpr h

def EqualBox (x y : Cube) : Bool :=
  Same x.r y.r && Same x.a y.a && Same x.k y.k && Same x.b y.b

theorem equalBox_sound {x y : Cube} (h : EqualBox x y = true) : x = y := by
  obtain ⟨⟨⟨hr,ha⟩,hk⟩,hb⟩ := (by simpa only [EqualBox,Bool.and_eq_true] using h :
    ((Same x.r y.r = true ∧ Same x.a y.a = true) ∧ Same x.k y.k = true) ∧ Same x.b y.b = true)
  cases x; cases y
  rw [Cube.mk.injEq]
  exact ⟨same_sound hr,same_sound ha,same_sound hk,same_sound hb⟩

def EqualLocal (x y : Local) : Bool :=
  EqualBox x.box y.box && Same x.v y.v && Same x.F y.F && Same x.R y.R &&
  Same x.z y.z && Same x.Fz y.Fz && Same x.h y.h && Same x.w y.w && Same x.W y.W &&
  Same x.Y y.Y && Same x.e y.e && Same x.L y.L && Same x.d y.d

theorem equalLocal_sound {x y : Local} (h : EqualLocal x y = true) : x = y := by
  simp only [EqualLocal,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb,hv⟩,hf⟩,hr⟩,hz⟩,hfz⟩,hh⟩,hw⟩,hW⟩,hy⟩,he⟩,hl⟩,hd⟩ := h
  cases x; cases y
  rw [Local.mk.injEq]
  exact ⟨equalBox_sound hb,same_sound hv,same_sound hf,same_sound hr,same_sound hz,
    same_sound hfz,same_sound hh,same_sound hw,same_sound hW,same_sound hy,same_sound he,
    same_sound hl,same_sound hd⟩

theorem stop {p : Panel} {j : Kind} {b : Cube} {n : Nat} (x : Local)
    (h : EqualLocal (evalregion table j b) x = true)
    (he : (rejected x || evalpass table p j x) = true) : Done p j b (n+1) := by
  apply discharge
  rw [evalsearch,equalLocal_sound h,if_pos he]

theorem descend {p : Panel} {j : Kind} {b : Cube} {n : Nat} (x : Cube)
    (h : EqualBox (evalregion table j b).box x = true)
    (hl : Done p j (split x (splitCoord j x)).1 n)
    (hr : Done p j (split x (splitCoord j x)).2 n) :
    Done p j b (n+1) := pair (equalBox_sound h) hl hr

end FreeOrder.FullInfo.Oracle
