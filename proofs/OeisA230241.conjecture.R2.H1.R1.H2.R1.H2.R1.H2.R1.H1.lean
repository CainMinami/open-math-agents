import OMAReductions.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1

theorem omaPos (n p : ℕ) (h1 : 1 ≤ p) (h2 : p < n) (h : p.Prime ∧ (3 * p - 10).Prime ∧ ((p - 1) * (n - p) - 1).Prime) : 0 < OeisA230241.a n := by
  unfold OeisA230241.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨p, Finset.mem_Ico.mpr ⟨h1, h2⟩, by rw [if_pos h]; norm_num⟩
theorem omaC0 : 0 < OeisA230241.a 1227 := omaPos 1227 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC1 : 0 < OeisA230241.a 1230 := omaPos 1230 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC2 : 0 < OeisA230241.a 1233 := omaPos 1233 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC3 : 0 < OeisA230241.a 1236 := omaPos 1236 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC4 : 0 < OeisA230241.a 1239 := omaPos 1239 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC5 : 0 < OeisA230241.a 1242 := omaPos 1242 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC6 : 0 < OeisA230241.a 1245 := omaPos 1245 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC7 : 0 < OeisA230241.a 1248 := omaPos 1248 331 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC8 : 0 < OeisA230241.a 1251 := omaPos 1251 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC9 : 0 < OeisA230241.a 1254 := omaPos 1254 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC10 : 0 < OeisA230241.a 1257 := omaPos 1257 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC11 : 0 < OeisA230241.a 1260 := omaPos 1260 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC12 : 0 < OeisA230241.a 1263 := omaPos 1263 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC13 : 0 < OeisA230241.a 1266 := omaPos 1266 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC14 : 0 < OeisA230241.a 1269 := omaPos 1269 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC15 : 0 < OeisA230241.a 1272 := omaPos 1272 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC16 : 0 < OeisA230241.a 1275 := omaPos 1275 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC17 : 0 < OeisA230241.a 1278 := omaPos 1278 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC18 : 0 < OeisA230241.a 1281 := omaPos 1281 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC19 : 0 < OeisA230241.a 1284 := omaPos 1284 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC20 : 0 < OeisA230241.a 1287 := omaPos 1287 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC21 : 0 < OeisA230241.a 1290 := omaPos 1290 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC22 : 0 < OeisA230241.a 1293 := omaPos 1293 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC23 : 0 < OeisA230241.a 1296 := omaPos 1296 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC24 : 0 < OeisA230241.a 1299 := omaPos 1299 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC25 : 0 < OeisA230241.a 1302 := omaPos 1302 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC26 : 0 < OeisA230241.a 1305 := omaPos 1305 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC27 : 0 < OeisA230241.a 1308 := omaPos 1308 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC28 : 0 < OeisA230241.a 1311 := omaPos 1311 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC29 : 0 < OeisA230241.a 1314 := omaPos 1314 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC30 : 0 < OeisA230241.a 1317 := omaPos 1317 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC31 : 0 < OeisA230241.a 1320 := omaPos 1320 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC32 : 0 < OeisA230241.a 1323 := omaPos 1323 109 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC33 : 0 < OeisA230241.a 1326 := omaPos 1326 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC34 : 0 < OeisA230241.a 1329 := omaPos 1329 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC35 : 0 < OeisA230241.a 1332 := omaPos 1332 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC36 : 0 < OeisA230241.a 1335 := omaPos 1335 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC37 : 0 < OeisA230241.a 1338 := omaPos 1338 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC38 : 0 < OeisA230241.a 1341 := omaPos 1341 157 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC39 : 0 < OeisA230241.a 1344 := omaPos 1344 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC40 : 0 < OeisA230241.a 1347 := omaPos 1347 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC41 : 0 < OeisA230241.a 1350 := omaPos 1350 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC42 : 0 < OeisA230241.a 1353 := omaPos 1353 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC43 : 0 < OeisA230241.a 1356 := omaPos 1356 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC44 : 0 < OeisA230241.a 1359 := omaPos 1359 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC45 : 0 < OeisA230241.a 1362 := omaPos 1362 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC46 : 0 < OeisA230241.a 1365 := omaPos 1365 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC47 : 0 < OeisA230241.a 1368 := omaPos 1368 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC48 : 0 < OeisA230241.a 1371 := omaPos 1371 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC49 : 0 < OeisA230241.a 1374 := omaPos 1374 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC50 : 0 < OeisA230241.a 1377 := omaPos 1377 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC51 : 0 < OeisA230241.a 1380 := omaPos 1380 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC52 : 0 < OeisA230241.a 1383 := omaPos 1383 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC53 : 0 < OeisA230241.a 1386 := omaPos 1386 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC54 : 0 < OeisA230241.a 1389 := omaPos 1389 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC55 : 0 < OeisA230241.a 1392 := omaPos 1392 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC56 : 0 < OeisA230241.a 1395 := omaPos 1395 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC57 : 0 < OeisA230241.a 1398 := omaPos 1398 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC58 : 0 < OeisA230241.a 1401 := omaPos 1401 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC59 : 0 < OeisA230241.a 1404 := omaPos 1404 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC60 : 0 < OeisA230241.a 1407 := omaPos 1407 79 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC61 : 0 < OeisA230241.a 1410 := omaPos 1410 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC62 : 0 < OeisA230241.a 1413 := omaPos 1413 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC63 : 0 < OeisA230241.a 1416 := omaPos 1416 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC64 : 0 < OeisA230241.a 1419 := omaPos 1419 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC65 : 0 < OeisA230241.a 1422 := omaPos 1422 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC66 : 0 < OeisA230241.a 1425 := omaPos 1425 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC67 : 0 < OeisA230241.a 1428 := omaPos 1428 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC68 : 0 < OeisA230241.a 1431 := omaPos 1431 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC69 : 0 < OeisA230241.a 1434 := omaPos 1434 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC70 : 0 < OeisA230241.a 1437 := omaPos 1437 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC71 : 0 < OeisA230241.a 1440 := omaPos 1440 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC72 : 0 < OeisA230241.a 1443 := omaPos 1443 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC73 : 0 < OeisA230241.a 1446 := omaPos 1446 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC74 : 0 < OeisA230241.a 1449 := omaPos 1449 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC75 : 0 < OeisA230241.a 1452 := omaPos 1452 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC76 : 0 < OeisA230241.a 1455 := omaPos 1455 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC77 : 0 < OeisA230241.a 1458 := omaPos 1458 163 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC78 : 0 < OeisA230241.a 1461 := omaPos 1461 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC79 : 0 < OeisA230241.a 1464 := omaPos 1464 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC80 : 0 < OeisA230241.a 1467 := omaPos 1467 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC81 : 0 < OeisA230241.a 1470 := omaPos 1470 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC82 : 0 < OeisA230241.a 1473 := omaPos 1473 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC83 : 0 < OeisA230241.a 1476 := omaPos 1476 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC84 : 0 < OeisA230241.a 1479 := omaPos 1479 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC85 : 0 < OeisA230241.a 1482 := omaPos 1482 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC86 : 0 < OeisA230241.a 1485 := omaPos 1485 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC87 : 0 < OeisA230241.a 1488 := omaPos 1488 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC88 : 0 < OeisA230241.a 1491 := omaPos 1491 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC89 : 0 < OeisA230241.a 1494 := omaPos 1494 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC90 : 0 < OeisA230241.a 1497 := omaPos 1497 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC91 : 0 < OeisA230241.a 1500 := omaPos 1500 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC92 : 0 < OeisA230241.a 1503 := omaPos 1503 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC93 : 0 < OeisA230241.a 1506 := omaPos 1506 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC94 : 0 < OeisA230241.a 1509 := omaPos 1509 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC95 : 0 < OeisA230241.a 1512 := omaPos 1512 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC96 : 0 < OeisA230241.a 1515 := omaPos 1515 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC97 : 0 < OeisA230241.a 1518 := omaPos 1518 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC98 : 0 < OeisA230241.a 1521 := omaPos 1521 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC99 : 0 < OeisA230241.a 1524 := omaPos 1524 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC100 : 0 < OeisA230241.a 1527 := omaPos 1527 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC101 : 0 < OeisA230241.a 1530 := omaPos 1530 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC102 : 0 < OeisA230241.a 1533 := omaPos 1533 541 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC103 : 0 < OeisA230241.a 1536 := omaPos 1536 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC104 : 0 < OeisA230241.a 1539 := omaPos 1539 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC105 : 0 < OeisA230241.a 1542 := omaPos 1542 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC106 : 0 < OeisA230241.a 1545 := omaPos 1545 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC107 : 0 < OeisA230241.a 1548 := omaPos 1548 151 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC108 : 0 < OeisA230241.a 1551 := omaPos 1551 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC109 : 0 < OeisA230241.a 1554 := omaPos 1554 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC110 : 0 < OeisA230241.a 1557 := omaPos 1557 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC111 : 0 < OeisA230241.a 1560 := omaPos 1560 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC112 : 0 < OeisA230241.a 1563 := omaPos 1563 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC113 : 0 < OeisA230241.a 1566 := omaPos 1566 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC114 : 0 < OeisA230241.a 1569 := omaPos 1569 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC115 : 0 < OeisA230241.a 1572 := omaPos 1572 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC116 : 0 < OeisA230241.a 1575 := omaPos 1575 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC117 : 0 < OeisA230241.a 1578 := omaPos 1578 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC118 : 0 < OeisA230241.a 1581 := omaPos 1581 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC119 : 0 < OeisA230241.a 1584 := omaPos 1584 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC120 : 0 < OeisA230241.a 1587 := omaPos 1587 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC121 : 0 < OeisA230241.a 1590 := omaPos 1590 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC122 : 0 < OeisA230241.a 1593 := omaPos 1593 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC123 : 0 < OeisA230241.a 1596 := omaPos 1596 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC124 : 0 < OeisA230241.a 1599 := omaPos 1599 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC125 : 0 < OeisA230241.a 1602 := omaPos 1602 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC126 : 0 < OeisA230241.a 1605 := omaPos 1605 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC127 : 0 < OeisA230241.a 1608 := omaPos 1608 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC128 : 0 < OeisA230241.a 1611 := omaPos 1611 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC129 : 0 < OeisA230241.a 1614 := omaPos 1614 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC130 : 0 < OeisA230241.a 1617 := omaPos 1617 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC131 : 0 < OeisA230241.a 1620 := omaPos 1620 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC132 : 0 < OeisA230241.a 1623 := omaPos 1623 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC133 : 0 < OeisA230241.a 1626 := omaPos 1626 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC134 : 0 < OeisA230241.a 1629 := omaPos 1629 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC135 : 0 < OeisA230241.a 1632 := omaPos 1632 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC136 : 0 < OeisA230241.a 1635 := omaPos 1635 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC137 : 0 < OeisA230241.a 1638 := omaPos 1638 151 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC138 : 0 < OeisA230241.a 1641 := omaPos 1641 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC139 : 0 < OeisA230241.a 1644 := omaPos 1644 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC140 : 0 < OeisA230241.a 1647 := omaPos 1647 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC141 : 0 < OeisA230241.a 1650 := omaPos 1650 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC142 : 0 < OeisA230241.a 1653 := omaPos 1653 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC143 : 0 < OeisA230241.a 1656 := omaPos 1656 151 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC144 : 0 < OeisA230241.a 1659 := omaPos 1659 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC145 : 0 < OeisA230241.a 1662 := omaPos 1662 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC146 : 0 < OeisA230241.a 1665 := omaPos 1665 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC147 : 0 < OeisA230241.a 1668 := omaPos 1668 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC148 : 0 < OeisA230241.a 1671 := omaPos 1671 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC149 : 0 < OeisA230241.a 1674 := omaPos 1674 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC150 : 0 < OeisA230241.a 1677 := omaPos 1677 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC151 : 0 < OeisA230241.a 1680 := omaPos 1680 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC152 : 0 < OeisA230241.a 1683 := omaPos 1683 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC153 : 0 < OeisA230241.a 1686 := omaPos 1686 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC154 : 0 < OeisA230241.a 1689 := omaPos 1689 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC155 : 0 < OeisA230241.a 1692 := omaPos 1692 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC156 : 0 < OeisA230241.a 1695 := omaPos 1695 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC157 : 0 < OeisA230241.a 1698 := omaPos 1698 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC158 : 0 < OeisA230241.a 1701 := omaPos 1701 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC159 : 0 < OeisA230241.a 1704 := omaPos 1704 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC160 : 0 < OeisA230241.a 1707 := omaPos 1707 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC161 : 0 < OeisA230241.a 1710 := omaPos 1710 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC162 : 0 < OeisA230241.a 1713 := omaPos 1713 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC163 : 0 < OeisA230241.a 1716 := omaPos 1716 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC164 : 0 < OeisA230241.a 1719 := omaPos 1719 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC165 : 0 < OeisA230241.a 1722 := omaPos 1722 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC166 : 0 < OeisA230241.a 1725 := omaPos 1725 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC167 : 0 < OeisA230241.a 1728 := omaPos 1728 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC168 : 0 < OeisA230241.a 1731 := omaPos 1731 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC169 : 0 < OeisA230241.a 1734 := omaPos 1734 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC170 : 0 < OeisA230241.a 1737 := omaPos 1737 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC171 : 0 < OeisA230241.a 1740 := omaPos 1740 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC172 : 0 < OeisA230241.a 1743 := omaPos 1743 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC173 : 0 < OeisA230241.a 1746 := omaPos 1746 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC174 : 0 < OeisA230241.a 1749 := omaPos 1749 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC175 : 0 < OeisA230241.a 1752 := omaPos 1752 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC176 : 0 < OeisA230241.a 1755 := omaPos 1755 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC177 : 0 < OeisA230241.a 1758 := omaPos 1758 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC178 : 0 < OeisA230241.a 1761 := omaPos 1761 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC179 : 0 < OeisA230241.a 1764 := omaPos 1764 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC180 : 0 < OeisA230241.a 1767 := omaPos 1767 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC181 : 0 < OeisA230241.a 1770 := omaPos 1770 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC182 : 0 < OeisA230241.a 1773 := omaPos 1773 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC183 : 0 < OeisA230241.a 1776 := omaPos 1776 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC184 : 0 < OeisA230241.a 1779 := omaPos 1779 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC185 : 0 < OeisA230241.a 1782 := omaPos 1782 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC186 : 0 < OeisA230241.a 1785 := omaPos 1785 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC187 : 0 < OeisA230241.a 1788 := omaPos 1788 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC188 : 0 < OeisA230241.a 1791 := omaPos 1791 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC189 : 0 < OeisA230241.a 1794 := omaPos 1794 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC190 : 0 < OeisA230241.a 1797 := omaPos 1797 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC191 : 0 < OeisA230241.a 1800 := omaPos 1800 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC192 : 0 < OeisA230241.a 1803 := omaPos 1803 79 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC193 : 0 < OeisA230241.a 1806 := omaPos 1806 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC194 : 0 < OeisA230241.a 1809 := omaPos 1809 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC195 : 0 < OeisA230241.a 1812 := omaPos 1812 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC196 : 0 < OeisA230241.a 1815 := omaPos 1815 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC197 : 0 < OeisA230241.a 1818 := omaPos 1818 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC198 : 0 < OeisA230241.a 1821 := omaPos 1821 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC199 : 0 < OeisA230241.a 1824 := omaPos 1824 151 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC200 : 0 < OeisA230241.a 1827 := omaPos 1827 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC201 : 0 < OeisA230241.a 1830 := omaPos 1830 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC202 : 0 < OeisA230241.a 1833 := omaPos 1833 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC203 : 0 < OeisA230241.a 1836 := omaPos 1836 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC204 : 0 < OeisA230241.a 1839 := omaPos 1839 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC205 : 0 < OeisA230241.a 1842 := omaPos 1842 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC206 : 0 < OeisA230241.a 1845 := omaPos 1845 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC207 : 0 < OeisA230241.a 1848 := omaPos 1848 223 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC208 : 0 < OeisA230241.a 1851 := omaPos 1851 157 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC209 : 0 < OeisA230241.a 1854 := omaPos 1854 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC210 : 0 < OeisA230241.a 1857 := omaPos 1857 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC211 : 0 < OeisA230241.a 1860 := omaPos 1860 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC212 : 0 < OeisA230241.a 1863 := omaPos 1863 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC213 : 0 < OeisA230241.a 1866 := omaPos 1866 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC214 : 0 < OeisA230241.a 1869 := omaPos 1869 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC215 : 0 < OeisA230241.a 1872 := omaPos 1872 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC216 : 0 < OeisA230241.a 1875 := omaPos 1875 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC217 : 0 < OeisA230241.a 1878 := omaPos 1878 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC218 : 0 < OeisA230241.a 1881 := omaPos 1881 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC219 : 0 < OeisA230241.a 1884 := omaPos 1884 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC220 : 0 < OeisA230241.a 1887 := omaPos 1887 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC221 : 0 < OeisA230241.a 1890 := omaPos 1890 79 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC222 : 0 < OeisA230241.a 1893 := omaPos 1893 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC223 : 0 < OeisA230241.a 1896 := omaPos 1896 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC224 : 0 < OeisA230241.a 1899 := omaPos 1899 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC225 : 0 < OeisA230241.a 1902 := omaPos 1902 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC226 : 0 < OeisA230241.a 1905 := omaPos 1905 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC227 : 0 < OeisA230241.a 1908 := omaPos 1908 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC228 : 0 < OeisA230241.a 1911 := omaPos 1911 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC229 : 0 < OeisA230241.a 1914 := omaPos 1914 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC230 : 0 < OeisA230241.a 1917 := omaPos 1917 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC231 : 0 < OeisA230241.a 1920 := omaPos 1920 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC232 : 0 < OeisA230241.a 1923 := omaPos 1923 79 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC233 : 0 < OeisA230241.a 1926 := omaPos 1926 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC234 : 0 < OeisA230241.a 1929 := omaPos 1929 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC235 : 0 < OeisA230241.a 1932 := omaPos 1932 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC236 : 0 < OeisA230241.a 1935 := omaPos 1935 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC237 : 0 < OeisA230241.a 1938 := omaPos 1938 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC238 : 0 < OeisA230241.a 1941 := omaPos 1941 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC239 : 0 < OeisA230241.a 1944 := omaPos 1944 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC240 : 0 < OeisA230241.a 1947 := omaPos 1947 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC241 : 0 < OeisA230241.a 1950 := omaPos 1950 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC242 : 0 < OeisA230241.a 1953 := omaPos 1953 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC243 : 0 < OeisA230241.a 1956 := omaPos 1956 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC244 : 0 < OeisA230241.a 1959 := omaPos 1959 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC245 : 0 < OeisA230241.a 1962 := omaPos 1962 157 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC246 : 0 < OeisA230241.a 1965 := omaPos 1965 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC247 : 0 < OeisA230241.a 1968 := omaPos 1968 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC248 : 0 < OeisA230241.a 1971 := omaPos 1971 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC249 : 0 < OeisA230241.a 1974 := omaPos 1974 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC250 : 0 < OeisA230241.a 1977 := omaPos 1977 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC251 : 0 < OeisA230241.a 1980 := omaPos 1980 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC252 : 0 < OeisA230241.a 1983 := omaPos 1983 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC253 : 0 < OeisA230241.a 1986 := omaPos 1986 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC254 : 0 < OeisA230241.a 1989 := omaPos 1989 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC255 : 0 < OeisA230241.a 1992 := omaPos 1992 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC256 : 0 < OeisA230241.a 1995 := omaPos 1995 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC257 : 0 < OeisA230241.a 1998 := omaPos 1998 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC258 : 0 < OeisA230241.a 2001 := omaPos 2001 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC259 : 0 < OeisA230241.a 2004 := omaPos 2004 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC260 : 0 < OeisA230241.a 2007 := omaPos 2007 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC261 : 0 < OeisA230241.a 2010 := omaPos 2010 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC262 : 0 < OeisA230241.a 2013 := omaPos 2013 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC263 : 0 < OeisA230241.a 2016 := omaPos 2016 457 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC264 : 0 < OeisA230241.a 2019 := omaPos 2019 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC265 : 0 < OeisA230241.a 2022 := omaPos 2022 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC266 : 0 < OeisA230241.a 2025 := omaPos 2025 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC267 : 0 < OeisA230241.a 2028 := omaPos 2028 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC268 : 0 < OeisA230241.a 2031 := omaPos 2031 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC269 : 0 < OeisA230241.a 2034 := omaPos 2034 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC270 : 0 < OeisA230241.a 2037 := omaPos 2037 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC271 : 0 < OeisA230241.a 2040 := omaPos 2040 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC272 : 0 < OeisA230241.a 2043 := omaPos 2043 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC273 : 0 < OeisA230241.a 2046 := omaPos 2046 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC274 : 0 < OeisA230241.a 2049 := omaPos 2049 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC275 : 0 < OeisA230241.a 2052 := omaPos 2052 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC276 : 0 < OeisA230241.a 2055 := omaPos 2055 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC277 : 0 < OeisA230241.a 2058 := omaPos 2058 109 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC278 : 0 < OeisA230241.a 2061 := omaPos 2061 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC279 : 0 < OeisA230241.a 2064 := omaPos 2064 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC280 : 0 < OeisA230241.a 2067 := omaPos 2067 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC281 : 0 < OeisA230241.a 2070 := omaPos 2070 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC282 : 0 < OeisA230241.a 2073 := omaPos 2073 193 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC283 : 0 < OeisA230241.a 2076 := omaPos 2076 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC284 : 0 < OeisA230241.a 2079 := omaPos 2079 97 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC285 : 0 < OeisA230241.a 2082 := omaPos 2082 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC286 : 0 < OeisA230241.a 2085 := omaPos 2085 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC287 : 0 < OeisA230241.a 2088 := omaPos 2088 331 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC288 : 0 < OeisA230241.a 2091 := omaPos 2091 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC289 : 0 < OeisA230241.a 2094 := omaPos 2094 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC290 : 0 < OeisA230241.a 2097 := omaPos 2097 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC291 : 0 < OeisA230241.a 2100 := omaPos 2100 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC292 : 0 < OeisA230241.a 2103 := omaPos 2103 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC293 : 0 < OeisA230241.a 2106 := omaPos 2106 331 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC294 : 0 < OeisA230241.a 2109 := omaPos 2109 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC295 : 0 < OeisA230241.a 2112 := omaPos 2112 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC296 : 0 < OeisA230241.a 2115 := omaPos 2115 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC297 : 0 < OeisA230241.a 2118 := omaPos 2118 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC298 : 0 < OeisA230241.a 2121 := omaPos 2121 277 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC299 : 0 < OeisA230241.a 2124 := omaPos 2124 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC300 : 0 < OeisA230241.a 2127 := omaPos 2127 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC301 : 0 < OeisA230241.a 2130 := omaPos 2130 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC302 : 0 < OeisA230241.a 2133 := omaPos 2133 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC303 : 0 < OeisA230241.a 2136 := omaPos 2136 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC304 : 0 < OeisA230241.a 2139 := omaPos 2139 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC305 : 0 < OeisA230241.a 2142 := omaPos 2142 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC306 : 0 < OeisA230241.a 2145 := omaPos 2145 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC307 : 0 < OeisA230241.a 2148 := omaPos 2148 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC308 : 0 < OeisA230241.a 2151 := omaPos 2151 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC309 : 0 < OeisA230241.a 2154 := omaPos 2154 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC310 : 0 < OeisA230241.a 2157 := omaPos 2157 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC311 : 0 < OeisA230241.a 2160 := omaPos 2160 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC312 : 0 < OeisA230241.a 2163 := omaPos 2163 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC313 : 0 < OeisA230241.a 2166 := omaPos 2166 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC314 : 0 < OeisA230241.a 2169 := omaPos 2169 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC315 : 0 < OeisA230241.a 2172 := omaPos 2172 157 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC316 : 0 < OeisA230241.a 2175 := omaPos 2175 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC317 : 0 < OeisA230241.a 2178 := omaPos 2178 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC318 : 0 < OeisA230241.a 2181 := omaPos 2181 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC319 : 0 < OeisA230241.a 2184 := omaPos 2184 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC320 : 0 < OeisA230241.a 2187 := omaPos 2187 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC321 : 0 < OeisA230241.a 2190 := omaPos 2190 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC322 : 0 < OeisA230241.a 2193 := omaPos 2193 199 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC323 : 0 < OeisA230241.a 2196 := omaPos 2196 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC324 : 0 < OeisA230241.a 2199 := omaPos 2199 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC325 : 0 < OeisA230241.a 2202 := omaPos 2202 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC326 : 0 < OeisA230241.a 2205 := omaPos 2205 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC327 : 0 < OeisA230241.a 2208 := omaPos 2208 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC328 : 0 < OeisA230241.a 2211 := omaPos 2211 151 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC329 : 0 < OeisA230241.a 2214 := omaPos 2214 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC330 : 0 < OeisA230241.a 2217 := omaPos 2217 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC331 : 0 < OeisA230241.a 2220 := omaPos 2220 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC332 : 0 < OeisA230241.a 2223 := omaPos 2223 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC333 : 0 < OeisA230241.a 2226 := omaPos 2226 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC334 : 0 < OeisA230241.a 2229 := omaPos 2229 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC335 : 0 < OeisA230241.a 2232 := omaPos 2232 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC336 : 0 < OeisA230241.a 2235 := omaPos 2235 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC337 : 0 < OeisA230241.a 2238 := omaPos 2238 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC338 : 0 < OeisA230241.a 2241 := omaPos 2241 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC339 : 0 < OeisA230241.a 2244 := omaPos 2244 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC340 : 0 < OeisA230241.a 2247 := omaPos 2247 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC341 : 0 < OeisA230241.a 2250 := omaPos 2250 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC342 : 0 < OeisA230241.a 2253 := omaPos 2253 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC343 : 0 < OeisA230241.a 2256 := omaPos 2256 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC344 : 0 < OeisA230241.a 2259 := omaPos 2259 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC345 : 0 < OeisA230241.a 2262 := omaPos 2262 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC346 : 0 < OeisA230241.a 2265 := omaPos 2265 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC347 : 0 < OeisA230241.a 2268 := omaPos 2268 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC348 : 0 < OeisA230241.a 2271 := omaPos 2271 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC349 : 0 < OeisA230241.a 2274 := omaPos 2274 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC350 : 0 < OeisA230241.a 2277 := omaPos 2277 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC351 : 0 < OeisA230241.a 2280 := omaPos 2280 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC352 : 0 < OeisA230241.a 2283 := omaPos 2283 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC353 : 0 < OeisA230241.a 2286 := omaPos 2286 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC354 : 0 < OeisA230241.a 2289 := omaPos 2289 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC355 : 0 < OeisA230241.a 2292 := omaPos 2292 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC356 : 0 < OeisA230241.a 2295 := omaPos 2295 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC357 : 0 < OeisA230241.a 2298 := omaPos 2298 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC358 : 0 < OeisA230241.a 2301 := omaPos 2301 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC359 : 0 < OeisA230241.a 2304 := omaPos 2304 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC360 : 0 < OeisA230241.a 2307 := omaPos 2307 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC361 : 0 < OeisA230241.a 2310 := omaPos 2310 79 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC362 : 0 < OeisA230241.a 2313 := omaPos 2313 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC363 : 0 < OeisA230241.a 2316 := omaPos 2316 97 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC364 : 0 < OeisA230241.a 2319 := omaPos 2319 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC365 : 0 < OeisA230241.a 2322 := omaPos 2322 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC366 : 0 < OeisA230241.a 2325 := omaPos 2325 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC367 : 0 < OeisA230241.a 2328 := omaPos 2328 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC368 : 0 < OeisA230241.a 2331 := omaPos 2331 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC369 : 0 < OeisA230241.a 2334 := omaPos 2334 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC370 : 0 < OeisA230241.a 2337 := omaPos 2337 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC371 : 0 < OeisA230241.a 2340 := omaPos 2340 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC372 : 0 < OeisA230241.a 2343 := omaPos 2343 79 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC373 : 0 < OeisA230241.a 2346 := omaPos 2346 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC374 : 0 < OeisA230241.a 2349 := omaPos 2349 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC375 : 0 < OeisA230241.a 2352 := omaPos 2352 37 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC376 : 0 < OeisA230241.a 2355 := omaPos 2355 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC377 : 0 < OeisA230241.a 2358 := omaPos 2358 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC378 : 0 < OeisA230241.a 2361 := omaPos 2361 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC379 : 0 < OeisA230241.a 2364 := omaPos 2364 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC380 : 0 < OeisA230241.a 2367 := omaPos 2367 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC381 : 0 < OeisA230241.a 2370 := omaPos 2370 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC382 : 0 < OeisA230241.a 2373 := omaPos 2373 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC383 : 0 < OeisA230241.a 2376 := omaPos 2376 61 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC384 : 0 < OeisA230241.a 2379 := omaPos 2379 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC385 : 0 < OeisA230241.a 2382 := omaPos 2382 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC386 : 0 < OeisA230241.a 2385 := omaPos 2385 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC387 : 0 < OeisA230241.a 2388 := omaPos 2388 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC388 : 0 < OeisA230241.a 2391 := omaPos 2391 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC389 : 0 < OeisA230241.a 2394 := omaPos 2394 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC390 : 0 < OeisA230241.a 2397 := omaPos 2397 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC391 : 0 < OeisA230241.a 2400 := omaPos 2400 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC392 : 0 < OeisA230241.a 2403 := omaPos 2403 313 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC393 : 0 < OeisA230241.a 2406 := omaPos 2406 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC394 : 0 < OeisA230241.a 2409 := omaPos 2409 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC395 : 0 < OeisA230241.a 2412 := omaPos 2412 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC396 : 0 < OeisA230241.a 2415 := omaPos 2415 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC397 : 0 < OeisA230241.a 2418 := omaPos 2418 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC398 : 0 < OeisA230241.a 2421 := omaPos 2421 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC399 : 0 < OeisA230241.a 2424 := omaPos 2424 31 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC400 : 0 < OeisA230241.a 2427 := omaPos 2427 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC401 : 0 < OeisA230241.a 2430 := omaPos 2430 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC402 : 0 < OeisA230241.a 2433 := omaPos 2433 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC403 : 0 < OeisA230241.a 2436 := omaPos 2436 67 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC404 : 0 < OeisA230241.a 2439 := omaPos 2439 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC405 : 0 < OeisA230241.a 2442 := omaPos 2442 13 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC406 : 0 < OeisA230241.a 2445 := omaPos 2445 7 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaC407 : 0 < OeisA230241.a 2448 := omaPos 2448 19 (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
theorem omaKey : ∀ j : Fin 408, 0 < OeisA230241.a (1227 + 3 * j.val) := by
  intro j
  fin_cases j
  · exact omaC0
  · exact omaC1
  · exact omaC2
  · exact omaC3
  · exact omaC4
  · exact omaC5
  · exact omaC6
  · exact omaC7
  · exact omaC8
  · exact omaC9
  · exact omaC10
  · exact omaC11
  · exact omaC12
  · exact omaC13
  · exact omaC14
  · exact omaC15
  · exact omaC16
  · exact omaC17
  · exact omaC18
  · exact omaC19
  · exact omaC20
  · exact omaC21
  · exact omaC22
  · exact omaC23
  · exact omaC24
  · exact omaC25
  · exact omaC26
  · exact omaC27
  · exact omaC28
  · exact omaC29
  · exact omaC30
  · exact omaC31
  · exact omaC32
  · exact omaC33
  · exact omaC34
  · exact omaC35
  · exact omaC36
  · exact omaC37
  · exact omaC38
  · exact omaC39
  · exact omaC40
  · exact omaC41
  · exact omaC42
  · exact omaC43
  · exact omaC44
  · exact omaC45
  · exact omaC46
  · exact omaC47
  · exact omaC48
  · exact omaC49
  · exact omaC50
  · exact omaC51
  · exact omaC52
  · exact omaC53
  · exact omaC54
  · exact omaC55
  · exact omaC56
  · exact omaC57
  · exact omaC58
  · exact omaC59
  · exact omaC60
  · exact omaC61
  · exact omaC62
  · exact omaC63
  · exact omaC64
  · exact omaC65
  · exact omaC66
  · exact omaC67
  · exact omaC68
  · exact omaC69
  · exact omaC70
  · exact omaC71
  · exact omaC72
  · exact omaC73
  · exact omaC74
  · exact omaC75
  · exact omaC76
  · exact omaC77
  · exact omaC78
  · exact omaC79
  · exact omaC80
  · exact omaC81
  · exact omaC82
  · exact omaC83
  · exact omaC84
  · exact omaC85
  · exact omaC86
  · exact omaC87
  · exact omaC88
  · exact omaC89
  · exact omaC90
  · exact omaC91
  · exact omaC92
  · exact omaC93
  · exact omaC94
  · exact omaC95
  · exact omaC96
  · exact omaC97
  · exact omaC98
  · exact omaC99
  · exact omaC100
  · exact omaC101
  · exact omaC102
  · exact omaC103
  · exact omaC104
  · exact omaC105
  · exact omaC106
  · exact omaC107
  · exact omaC108
  · exact omaC109
  · exact omaC110
  · exact omaC111
  · exact omaC112
  · exact omaC113
  · exact omaC114
  · exact omaC115
  · exact omaC116
  · exact omaC117
  · exact omaC118
  · exact omaC119
  · exact omaC120
  · exact omaC121
  · exact omaC122
  · exact omaC123
  · exact omaC124
  · exact omaC125
  · exact omaC126
  · exact omaC127
  · exact omaC128
  · exact omaC129
  · exact omaC130
  · exact omaC131
  · exact omaC132
  · exact omaC133
  · exact omaC134
  · exact omaC135
  · exact omaC136
  · exact omaC137
  · exact omaC138
  · exact omaC139
  · exact omaC140
  · exact omaC141
  · exact omaC142
  · exact omaC143
  · exact omaC144
  · exact omaC145
  · exact omaC146
  · exact omaC147
  · exact omaC148
  · exact omaC149
  · exact omaC150
  · exact omaC151
  · exact omaC152
  · exact omaC153
  · exact omaC154
  · exact omaC155
  · exact omaC156
  · exact omaC157
  · exact omaC158
  · exact omaC159
  · exact omaC160
  · exact omaC161
  · exact omaC162
  · exact omaC163
  · exact omaC164
  · exact omaC165
  · exact omaC166
  · exact omaC167
  · exact omaC168
  · exact omaC169
  · exact omaC170
  · exact omaC171
  · exact omaC172
  · exact omaC173
  · exact omaC174
  · exact omaC175
  · exact omaC176
  · exact omaC177
  · exact omaC178
  · exact omaC179
  · exact omaC180
  · exact omaC181
  · exact omaC182
  · exact omaC183
  · exact omaC184
  · exact omaC185
  · exact omaC186
  · exact omaC187
  · exact omaC188
  · exact omaC189
  · exact omaC190
  · exact omaC191
  · exact omaC192
  · exact omaC193
  · exact omaC194
  · exact omaC195
  · exact omaC196
  · exact omaC197
  · exact omaC198
  · exact omaC199
  · exact omaC200
  · exact omaC201
  · exact omaC202
  · exact omaC203
  · exact omaC204
  · exact omaC205
  · exact omaC206
  · exact omaC207
  · exact omaC208
  · exact omaC209
  · exact omaC210
  · exact omaC211
  · exact omaC212
  · exact omaC213
  · exact omaC214
  · exact omaC215
  · exact omaC216
  · exact omaC217
  · exact omaC218
  · exact omaC219
  · exact omaC220
  · exact omaC221
  · exact omaC222
  · exact omaC223
  · exact omaC224
  · exact omaC225
  · exact omaC226
  · exact omaC227
  · exact omaC228
  · exact omaC229
  · exact omaC230
  · exact omaC231
  · exact omaC232
  · exact omaC233
  · exact omaC234
  · exact omaC235
  · exact omaC236
  · exact omaC237
  · exact omaC238
  · exact omaC239
  · exact omaC240
  · exact omaC241
  · exact omaC242
  · exact omaC243
  · exact omaC244
  · exact omaC245
  · exact omaC246
  · exact omaC247
  · exact omaC248
  · exact omaC249
  · exact omaC250
  · exact omaC251
  · exact omaC252
  · exact omaC253
  · exact omaC254
  · exact omaC255
  · exact omaC256
  · exact omaC257
  · exact omaC258
  · exact omaC259
  · exact omaC260
  · exact omaC261
  · exact omaC262
  · exact omaC263
  · exact omaC264
  · exact omaC265
  · exact omaC266
  · exact omaC267
  · exact omaC268
  · exact omaC269
  · exact omaC270
  · exact omaC271
  · exact omaC272
  · exact omaC273
  · exact omaC274
  · exact omaC275
  · exact omaC276
  · exact omaC277
  · exact omaC278
  · exact omaC279
  · exact omaC280
  · exact omaC281
  · exact omaC282
  · exact omaC283
  · exact omaC284
  · exact omaC285
  · exact omaC286
  · exact omaC287
  · exact omaC288
  · exact omaC289
  · exact omaC290
  · exact omaC291
  · exact omaC292
  · exact omaC293
  · exact omaC294
  · exact omaC295
  · exact omaC296
  · exact omaC297
  · exact omaC298
  · exact omaC299
  · exact omaC300
  · exact omaC301
  · exact omaC302
  · exact omaC303
  · exact omaC304
  · exact omaC305
  · exact omaC306
  · exact omaC307
  · exact omaC308
  · exact omaC309
  · exact omaC310
  · exact omaC311
  · exact omaC312
  · exact omaC313
  · exact omaC314
  · exact omaC315
  · exact omaC316
  · exact omaC317
  · exact omaC318
  · exact omaC319
  · exact omaC320
  · exact omaC321
  · exact omaC322
  · exact omaC323
  · exact omaC324
  · exact omaC325
  · exact omaC326
  · exact omaC327
  · exact omaC328
  · exact omaC329
  · exact omaC330
  · exact omaC331
  · exact omaC332
  · exact omaC333
  · exact omaC334
  · exact omaC335
  · exact omaC336
  · exact omaC337
  · exact omaC338
  · exact omaC339
  · exact omaC340
  · exact omaC341
  · exact omaC342
  · exact omaC343
  · exact omaC344
  · exact omaC345
  · exact omaC346
  · exact omaC347
  · exact omaC348
  · exact omaC349
  · exact omaC350
  · exact omaC351
  · exact omaC352
  · exact omaC353
  · exact omaC354
  · exact omaC355
  · exact omaC356
  · exact omaC357
  · exact omaC358
  · exact omaC359
  · exact omaC360
  · exact omaC361
  · exact omaC362
  · exact omaC363
  · exact omaC364
  · exact omaC365
  · exact omaC366
  · exact omaC367
  · exact omaC368
  · exact omaC369
  · exact omaC370
  · exact omaC371
  · exact omaC372
  · exact omaC373
  · exact omaC374
  · exact omaC375
  · exact omaC376
  · exact omaC377
  · exact omaC378
  · exact omaC379
  · exact omaC380
  · exact omaC381
  · exact omaC382
  · exact omaC383
  · exact omaC384
  · exact omaC385
  · exact omaC386
  · exact omaC387
  · exact omaC388
  · exact omaC389
  · exact omaC390
  · exact omaC391
  · exact omaC392
  · exact omaC393
  · exact omaC394
  · exact omaC395
  · exact omaC396
  · exact omaC397
  · exact omaC398
  · exact omaC399
  · exact omaC400
  · exact omaC401
  · exact omaC402
  · exact omaC403
  · exact omaC404
  · exact omaC405
  · exact omaC406
  · exact omaC407

theorem OMA.solution : OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intro n h1 h2 h3 _
  obtain ⟨j, rfl⟩ : ∃ j, n = 1227 + 3 * j := ⟨(n - 1227) / 3, by omega⟩
  exact omaKey ⟨j, by omega⟩
