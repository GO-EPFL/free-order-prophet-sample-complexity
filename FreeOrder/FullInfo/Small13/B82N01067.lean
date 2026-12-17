import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q129xRead1 : Source := ⟨0x03900,0x04000007431cf988,0x04000007431d020f⟩
private theorem q129xRead1Ok : q129xRead1.Valid 1 Sample.v :=
  (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead2 : Source := ⟨0x03c00,0x0400000605424b43,0x04000006054252af⟩
private theorem q129xRead2Ok : q129xRead2.Valid 1 Sample.v :=
  (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead3 : Source := ⟨0x0538,0x040000b8c0184e81,0x040000b8c0186475⟩
private theorem q129xRead3Ok : q129xRead3.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=312) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead4 : Source := ⟨0x0539,0x040000b8b48ca959,0x040000b8b48cbf50⟩
private theorem q129xRead4Ok : q129xRead4.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=313) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead5 : Source := ⟨0x029e,0x040000d95ed86dcb,0x040000d95ed87ae3⟩
private theorem q129xRead5Ok : q129xRead5.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=158) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead6 : Source := ⟨0x029f,0x040000d95142ecf0,0x040000d95142fa0c⟩
private theorem q129xRead6Ok : q129xRead6.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=159) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead7 : Source := ⟨0x030a2,0x0400000c4050daec,0x0400000c4050e749⟩
private theorem q129xRead7Ok : q129xRead7.Valid 1 Sample.v :=
  (Grid.verified12288.1.slice (i:=162) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead8 : Source := ⟨0x036c8,0x0400000857a6a0a6,0x0400000857a6aa14⟩
private theorem q129xRead8Ok : q129xRead8.Valid 1 Sample.v :=
  (Grid.verified13824.1.slice (i:=200) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead9 : Source := ⟨0x0538,0x0400008f21345280,0x0400008f2135deaf⟩
private theorem q129xRead9Ok : q129xRead9.Valid 1 Sample.phi :=
  (Grid.certified1280.phi.slice (i:=56) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead10 : Source := ⟨0x0538,0x040000325bb45e52,0x040000325bbc4f70⟩
private theorem q129xRead10Ok : q129xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1280.dphi.slice (i:=56) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead11 : Source := ⟨0x0539,0x040000325d546645,0x040000325d5c546e⟩
private theorem q129xRead11Ok : q129xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1280.dphi.slice (i:=57) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead12 : Source := ⟨0x085d,0x040000998cbcbaea,0x040000998cbde44e⟩
private theorem q129xRead12Ok : q129xRead12.Valid 1 Sample.phi :=
  (Grid.certified2048.phi.slice (i:=93) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead13 : Source := ⟨0x085d,0x04000037ca3b7ef0,0x04000037ca3ec772⟩
private theorem q129xRead13Ok : q129xRead13.Valid 1 Sample.dphi :=
  (Grid.certified2048.dphi.slice (i:=93) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead14 : Source := ⟨0x085e,0x04000037cc1122d0,0x04000037cc146a98⟩
private theorem q129xRead14Ok : q129xRead14.Valid 1 Sample.dphi :=
  (Grid.certified2048.dphi.slice (i:=94) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead15 : Source := ⟨0x0538,0x040000da71251eca,0x040000da71256219⟩
private theorem q129xRead15Ok : q129xRead15.Valid 1 Sample.sinc :=
  (Grid.certified1280.sinc.slice (i:=56) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead16 : Source := ⟨0x085e,0x040000c75a189dab,0x040000c75a18d44e⟩
private theorem q129xRead16Ok : q129xRead16.Valid 1 Sample.sinc :=
  (Grid.certified2048.sinc.slice (i:=94) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead17 : Source := ⟨0x0538,0x0400007ee08bff63,0x0400007ee08c2ccf⟩
private theorem q129xRead17Ok : q129xRead17.Valid 1 Sample.th :=
  (Grid.certified1280.th.slice (i:=56) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead18 : Source := ⟨0x085e,0x0400007d2919bcc4,0x0400007d2919e7d9⟩
private theorem q129xRead18Ok : q129xRead18.Valid 1 Sample.th :=
  (Grid.certified2048.th.slice (i:=94) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead19 : Source := ⟨0x03a80,0x040000069cbde795,0x040000069cbdef8a⟩
private theorem q129xRead19Ok : q129xRead19.Valid 1 Sample.v :=
  (Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead20 : Source := ⟨0x03900,0x040002172dc64f49,0x04000217328e3b37⟩
private theorem q129xRead20Ok : q129xRead20.Valid 1 Sample.U :=
  (Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead21 : Source := ⟨0x03c01,0x04000224b8e19ecc,0x04000224bd49decd⟩
private theorem q129xRead21Ok : q129xRead21.Valid 1 Sample.U :=
  (Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead22 : Source := ⟨0x03a80,0x0400021e1559ae52,0x0400021e19f2083e⟩
private theorem q129xRead22Ok : q129xRead22.Valid 1 Sample.U :=
  (Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead23 : Source := ⟨0x03a81,0x0400021e19dbf210,0x0400021e1e742c1a⟩
private theorem q129xRead23Ok : q129xRead23.Valid 1 Sample.U :=
  (Grid.verified14848.2.slice (i:=129) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead24 : Source := ⟨0x0d77,0x0400006e58af16cc,0x0400006e58af37b2⟩
private theorem q129xRead24Ok : q129xRead24.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=375) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead25 : Source := ⟨0x02a7,0x040000d8e4b5710f,0x040000d8e4b57e4d⟩
private theorem q129xRead25Ok : q129xRead25.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=167) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead26 : Source := ⟨0x085d,0x04000097c93e8c00,0x04000097c93ea891⟩
private theorem q129xRead26Ok : q129xRead26.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=93) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead27 : Source := ⟨0x0aaf,0x040000834bb9dffe,0x040000834bb9ff52⟩
private theorem q129xRead27Ok : q129xRead27.Valid 1 Sample.v :=
  (Grid.verified2560.1.slice (i:=175) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q129xRead28 : Source := ⟨0x01689,0x0400003e9909924d,0x0400003e9909b0ca⟩
private theorem q129xRead28Ok : q129xRead28.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=137) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
def q129xInput : Cubes := ⟨⟨⟨0x0400039000000000,true⟩,⟨0x040003c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000073cc71c71c,true⟩,⟨0x040000b9e638e38e,true⟩⟩,⟨⟨0x04000080cc75f4e3,true⟩,⟨0x040000d478cd0560,true⟩⟩⟩
def q129xLeaf : LeafData := ⟨⟨⟨q129xRead1,q129xRead2⟩,⟨⟨0x0400005380000000,true⟩,⟨q129xRead3,q129xRead4⟩⟩,⟨⟨0x04000029e0000000,true⟩,⟨q129xRead5,q129xRead6⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q129xRead7,q129xRead8⟩,⟨⟨q129xRead9,⟨q129xRead10,q129xRead11⟩⟩,⟨q129xRead12,⟨q129xRead13,q129xRead14⟩⟩⟩,⟨q129xRead15,q129xRead16⟩,⟨q129xRead17,q129xRead18⟩,⟨⟨0x0400010045ab5d63,0x040001009667a6fe⟩,⟨0x040000c50e6f4f72,0x0400012bf4352618⟩,⟨0x0400016088f1a417,0x0400023519d08a5a⟩,⟨0x040000b8d0e13e24,true⟩,⟨0x04000099941c1087,true⟩⟩⟩,⟨⟨q129xRead19,none⟩,⟨⟨q129xRead20,q129xRead21⟩,⟨q129xRead22,q129xRead23⟩,q129xRead24,q129xRead25,⟨0x040001062a60fdd8,0x0400010779645ebb⟩,⟨0x0400021f9eb1f188,0x0400021f9ec11306⟩,⟨0x04000234dfc03fdb,0x04000234dfd09627⟩⟩,⟨⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000a81b549a74,0x040000c1096cf5d3,0x040000bd1a81dccc,0x040000bd1a81dccd⟩,⟨0x040000dac3c57364,0x040000e057f9f643,0x040000dda658b3d2,0x040000dda658b3d3⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000fad537e441,0x040000fd4d250413,0x040000fc28f135e6,0x040000fc28f135e7⟩⟩,⟨0x0400021f9eb1f188,0x04000234dfd09627,0x0400022a67b7f83f,0x0400022a67b7f840⟩,⟨0x0400308b48c66922,0x04005ddcb3176b61,0x040041aa5baf3e7e,0x040041aa5baf3e7f⟩,⟨⟨0x040001638e38e38d,0x0400021555555558,0x040001aaaaaaaaac,0x040001aaaaaaaaad⟩,⟨0x0400010000000000,0x0400010000000000,0x0400010000000000,0x0400010000000000⟩,0x0400308b48c66922,0x04005ddcb3176b61⟩⟩,none⟩
theorem q129xLeafValid : q129xLeaf.Valid 1 := ⟨⟨⟨q129xRead1Ok,q129xRead2Ok⟩,⟨q129xRead3Ok,q129xRead4Ok⟩,⟨q129xRead5Ok,q129xRead6Ok⟩,⟨q129xRead7Ok,q129xRead8Ok⟩,⟨⟨q129xRead9Ok,⟨q129xRead10Ok,q129xRead11Ok⟩⟩,⟨q129xRead12Ok,⟨q129xRead13Ok,q129xRead14Ok⟩⟩⟩,⟨q129xRead15Ok,q129xRead16Ok⟩,⟨q129xRead17Ok,q129xRead18Ok⟩⟩,⟨⟨q129xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q129xRead20Ok,q129xRead21Ok⟩,⟨q129xRead22Ok,q129xRead23Ok⟩,q129xRead24Ok,q129xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q129xPay : BasicRead := ⟨⟨q129xRead3,q129xRead26⟩,⟨q129xRead27,q129xRead28⟩,(.left ⟨0x0400004d49eb9d25,0x0400005873db0169⟩ ⟨⟨0x04000106e5402c0b,0x04000153723d2fae⟩,⟨0x04000092694fedfa,0x040000d51f1f627d⟩⟩ ⟨⟨0x040001113464ffef,0x040001d58a37d0c9⟩,⟨0x04000061cd703238,0x040000d0c83c2aa1⟩⟩ ⟨⟨0x040001250457da05,0x0400028fc99ef188⟩,⟨0x0400003ae02b11cf,0x040000c87ef174e6⟩⟩),⟨0x04000274bc3d8e99,0x04000274bc3d8e9a⟩,⟨0x040023404f846570,0x040023404f846571⟩⟩
theorem q129xPayValid : q129xPay.Valid 1 := ⟨⟨q129xRead3Ok,q129xRead26Ok⟩,⟨q129xRead27Ok,q129xRead28Ok⟩⟩
theorem q129xCheck : q129xLeaf.basic 1 p13 .small q129xInput q129xPay = true := by decide +kernel
theorem q129xDone  : Solved p13 .small 82 1 q129xInput := q129xLeafValid.basic q129xPayValid q129xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
