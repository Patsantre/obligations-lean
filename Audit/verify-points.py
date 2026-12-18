"""Generate Audit/Points.md from the verified PDF index and reviewed proof references."""
import sys
import csv
import re
from pathlib import Path

root = Path("Audit")
review = """1.1/1 ../Obligations/Basic openingDefeatsRestraint Нарушение запрета открыть магазин при заданном периоде
1.1/2 BookRewardOrigin confirmed Награда и расходы при заданных фактах и сумме, без оценки размера
1.1/3 BookTextConduct all_six Шесть ситуаций при полном наборе условий примера
1.2/1 BookPrioritySearch chosen_exact Первый применимый уровень по одному вопросу при заданном порядке
1.2/2 BookPriorityLedger scope311 Частичный возврат обогащения при заданной квалификации
1.2/3 BookPriorityBranches accord_joint Отступное при реституции в пределах заданных ограничений
1.3/1 BookPartiesUnknown ambiguity_exact Неопределённость кредитора при непустом наборе версий об одном лице
1.3/2 BookPartiesMutual purchase_exact Встречные роли в купле-продаже при разных сторонах
1.3/3 BookPartiesBenefits named_surety Упоминание постороннего как поручителя в примере
1.4/1 BookRemediesGoods buyer_exact Выбор покупателя в примере с качеством товара
1.4/2 BookRemediesBinding first_exact Первое допустимое заявление при фиксированных условиях
1.5/§ BookRemediesWork never_compel Предел требования замены в примере подряда
1.6/1 BookCoercionWork no_order Исключение понуждения к ремонту в авторском прочтении
1.6/2 BookCoercionMoney amounts_exact Астрент и дополнительные расходы в двух вариантах примера
2.1/§ BookRanksSources proper_exact Совпадение предложения с выбранными стандартами для каждого вопроса
2.3/§ BookTermsExpenses assignment_exact Согласуемость распределения расходов после толкования источников
2.5/§ BookTermsParts joint_part Совместимость проверки делимости с прежним правилом о частях
2.9/§ EarlyPerformanceConsistency setoff_at_offer Срок для зачёта при раннем предложении
2.13/§ MaintenanceConsistency ledger_conserves Баланс платежей по двум периодам при заданной индексации
2.14/§ PerformanceCostConsistency component_balance Остатки компонентов при заданной очередности
2.18/§ BookMatrixModel witness_iff Распределение долей по заданным итогам и платежам
2.21/§ PluralConsistency personal_event_preserves_other Граница действия личного возражения содолжника
2.25/§ BookTriggerExercise exercise_iff Осуществление права через доставленное заявление при заданных датах
3.3/§ BookForfeitForm form_iff Проверка соглашения о неустойке для указанного нарушения
3.7/§ BookGuarantorTests writings Устное соглашение и пределы общего поручительства в примере
3.17/§ BookDispatchUncertain precise Сравнение моментов при неопределённом порядке внутри дня
3.20/§ BookBeneficiaryTests check_iff Согласуемость набора наблюдений об убытках в реконструкции
3.28/§ BookAssetTests shares Пример с передачей акций
4.2/§ BookPersonalMove classified Личный характер требования как заданный признак
4.5/§ BookBoundaryCommon check_iff Совместимость возражений с общей датой уведомления
4.13/§ BookInvokeTests distinction Личное возражение и неоплата за принятие долга в примере
4.16/§ BookPackageTests casesOfWork Проверки передачи договора подряда при разных данных о делимости
5.6/§ BookRepairRoute gap Разница двух расчётов после возврата средств в реконструкции
5.7/§ BookEarliestTests exact Очередность в заданной модели конкуренции
5.11/§ BookStaffTests classified Результат проверки работника по трём входным признакам
5.12/§ BookDelegateTests routing Направление требования при заданной ответственности исполнителя
6.3/§ BookAccordTests laterDate Два события при предоставлении отступного
6.4/§ BookOffsetTests maximal Максимальный зачёт при заданном пределе заявления
6.5/§ BookProhibitTests veto Один установленный запрет при фиксированных требованиях
6.6/§ BookAssignedTests boundaryCase Совпадение момента возникновения основания с уведомлением
6.7/§ BookUnionTests same Совпадение двух ранее разных сторон после замены
6.13/§ BookWindupTests shared Сопоставление ликвидации и исключения при заданном дополнительном признаке
2.2/1 BookRanksPact single_scope Предел согласованных перечислений младших кредиторов
2.2/2 BookRanksBanks once Однократный учёт платежа в сумме требований
2.2/3 BookRanksPact outsider Должник вне состава участников соглашения
2.4/1 BookTermsAuthority extends_origin Источник права на одностороннее действие в классифицированных случаях
2.4/2 BookTermsAuthority mixed Пределы договорной оговорки при разном статусе сторон
2.4/3 BookTermsFees subscription_exact Плата в примере подписки
2.6/1 BookReceiptRisk actual_receipt Условия полного зачёта наличных к дате среза
2.6/2 BookReceiptWait special Запрос нотариального подтверждения при простой письменной форме
2.7/2 BookPayerTests garden_cases Пример принятия исполнения без возложения до и после просрочки
2.7/3 BookPayerOffer personal Личное исполнение и отсутствие просрочки кредитора в примере
2.7/4 BookPayerMethods offset_exact Событие зачёта при заданной обязанности принять
2.7/5 BookPayerShares moved_exact Переход доли требования при заданных фактах
2.7/6 BookPayerDefects separate_claims Различение дефекта исполнения и собственной просрочки продавца
2.8/1 BookClockAdvance advance_dates Срок от даты полного аванса
2.8/2 BookClockDemand demand_schedule Расписание после востребования
2.10/1 BookSiteInitial one_place Единственность места при согласованных указаниях
2.10/1/1 BookSiteInitial six Недвижимость по месту нахождения
2.10/1/2 BookSiteInitial six Передача при перевозке по заданному месту
2.10/1/3 BookSiteInitial six Известное место для передачи предпринимателем
2.10/1/4 BookSiteInitial six Наличные по адресу кредитора
2.10/1/5 BookSiteInitial six Безналичный платёж при заданном месте банка
2.10/1/6 BookSiteInitial six Остальные случаи по адресу должника
2.10/2 BookSiteMoves allocation Дополнительные расходы и риски при изменении места
2.11/1 BookMediumRule rubles Номинальная сумма в рублях без конвертации
2.11/2 BookFXPolicy defaults Официальный курс на день платежа при отсутствии иных указаний
2.11/3 BookMediumReadings direct Платёж непосредственно в иностранной валюте при заданной допустимости
2.12/1 BookYieldPeriod charges Условия начисления 20 единиц в заданном периоде
2.12/2 BookYieldTests increased Увеличение базы при согласованной капитализации
2.15/1 BookImputeChoice priority Своевременное указание должника для пары долгов
2.15/2 BookImputeChoice unsecured Приоритет необеспеченного долга в паре
2.15/3 BookImputeGroup exact_shares Распределение в представимых пропорциях
2.16/1 BookSlotHolder after_deadline Преемник права выбора при пропуске срока должником
2.16/2 BookSlotHolder after_deadline Переход выбора после пропуска срока другой стороной
2.17/1 BookStartCourse after_start Предел требования после начала исполнения в реконструкции
2.17/2 BookStartPresumption presumption Состав доступных требований при неопределённости вида обязательства
2.19/1 BookJointBasisFacts bases Предпосылки солидарности в заданной модели
2.19/2 BookJointBasisTests exception_scope Предпринимательский режим с исключением для одной стороны
2.20/1 BookDemandGroup any_group Предъявление любой непустой группе в пределах остатка
2.20/2 BookDemandHistory exact_threshold Порог остатка для последовательности событий
2.22/1 BookLossShareSettlement full Освобождение всех при полном покрытии зачётом
2.22/2 BookLossShareBurden conserved Сохранение бремени при распределении потери
2.22/3 BookLossShareSettlement form_independent Сопоставление зачёта и платежа во внутренних расчётах
2.23/1 BookPriorityClaimRoutes free_iff Свободный выбор при отсутствии действующих требований
2.23/2 BookPriorityClaimTests delay Личная отсрочка в примере с двумя кредиторами
2.23/3 BookPriorityClaimTests release Полное покрытие остатка одному кредитору
2.23/4 BookPriorityClaimDistribution transfers Внутренние перечисления при заданном распределении
2.24/1 BookLodgeTraceResult route_iff Условия обычного депозита в редакции книги
2.24/1/1 BookLodgeTraceResult cause Отсутствие кредитора и получателя при невозможности исполнения
2.24/1/2 BookLodgeTraceResult cause Недееспособность при отсутствии представителя
2.24/1/3 BookLodgeTraceResult cause Очевидная неопределённость кредитора как входное условие
2.24/1/4 BookLodgeTraceResult cause Уклонение и иная просрочка кредитора
2.24/1.1 BookLodgeTraceResult route_iff Договорная ветвь при заданном месте и предмете
2.24/2 BookLodgeTraceConsequences effects Эффект внесения по фазам депозита
2.24/3 BookLodgeTraceConsequences refund Остаток цены после возврата
2.26/1 BookSynallagmaTests prepayment Связь между поставкой и требованием предоплаты в примере
2.26/2 BookSynallagmaProtection partition Разделение остатка при недопоставке
2.26/3 BookSynallagmaSuits suit_iff Предел иска для однородной партии
2.7/1 BookPayerOffer extension При наличии возложения результат совпадает с базовой проверкой
2.26/4 BookSynallagmaTests scope_test Приостановление до полного предоставления по договорному условию
3.1/1 BookAccessoryBasis collateral Акцессорные способы в пределах заданной классификации
3.1/2 BookAccessoryPool invalid Нулевое покрытие недействительным инструментом при фиксированном долге
3.1/3 BookAccessoryBasis restitution Обеспечение возврата при реституции
3.1/4 BookAccessoryBasis closed Нулевой остаток основного долга и отдельная ветвь независимой гарантии
3.2/1 BookForfeitTariff capped Расчёт с верхним пределом по заданному тарифу
3.2/2 BookForfeitTests excuses Исключение начисления по обстоятельствам примера
3.4/1 BookForfeitLaw floor Выбор тарифа при наличии законной неустойки
3.4/2 BookForfeitCases raised_ok Увеличение ставки в примере
3.5/1 BookForfeitReview primary_review Допустимость снижения при установленных предпосылках
3.5/2 BookForfeitReview disputed Влияние квалификации увеличенной законной неустойки
3.5/3 BookForfeitJudgment offset_loss Расчёт при зачётной неустойке и убытках
3.6/1 BookGuarantorForm form_iff Проверки заключения при письменном соглашении
3.6/2 BookGuarantorForm form_iff Законное основание передано как входной признак
3.6/3 BookGuarantorForm selection Выбор заданного долга по сторонам и объёму обеспечения
3.8/2 BookGuarantorLimit one_limit Общий предел для портфеля
3.8/3 BookGuarantorPair both Внутренний расчёт двух совместных поручителей
3.8/4 BookGuarantorLoss positive Условия положительного освобождения при утрате обеспечения
3.9/1 BookSubrogationPlea survives Признание долга и отказ от возражений должником
3.9/2 BookSubrogationPlea can_refuse Распределение одного встречного требования между двумя долгами в реконструкции
3.9/3 BookSubrogationTests heir_example Риск поручителя в примере с наследством
3.9/4 BookSubrogationTests priority_example Приоритет первоначального кредитора в выручке от залога
3.9/5 BookSubrogationPlea survives Договорный запрет возражений при указанных позициях должника
3.10/1 BookSubrogationTests interest_in_base Состав суммы для начисления процентов после платежа поручителем
3.10/2 BookSubrogationTests interest_in_base Непереданные документы и передача обеспечения по поставке
3.11/1 BookWarningDuty difference Условие расхождения трактовок извещения о возражениях
3.11/2 BookWarningReport posted_twice Последствия двух платежей в заданном журнале
3.12/1 BookDischargeParts liquidation Момент ликвидации в реконструкции
3.12/2 BookDischargeConditions fallback Сохранение прежних условий при несогласованном изменении без дробления
3.12/3 BookDischargeSuccession ended_iff Проверка прекращения при переводе долга
3.12/4 BookDischargeTests succession_cases Сопоставление видов правопреемства в примерах
3.12/5 BookDischargeConditions refusal_persists Последствия отказа принять исполнение
3.12/6 BookDischargeTests dates Проверка дат в примерах
3.13/1 BookPromiseAmount evaluates Вычисление суммы по формуле модели
3.13/2 BookPromisePaper writing Устная форма или недостоверное содержание записи
3.13/3 BookPromisePaper other Ветвь правил поручительства для иного гаранта
3.13/4 BookPromiseReview review_iff Условия проверки представленного документа
3.13/5 BookPromiseTests goods Пример предоставления родовых вещей
3.14/1 BookAutonomySeparate separate Независимость от изменений в обеспечиваемом отношении
3.14/3 BookAutonomyPermission permission Условия зачёта требования от принципала
3.15/1 BookRevokeForm missing Без полномочия отзыв отклонён для всех трёх форм сообщения в примере
3.15/2 BookRevokeForm form Форма отзыва при четырёх вариантах оговорки и заданных свойствах сообщения
3.15/3 BookRevokeEffect ordinary Получение согласия бенефициара в примере отзыва
3.15/4 BookRevisionAgreement agreed Согласие принципала по затронутому полю в реконструкции
3.16/1 BookPairSingle transfer Проверка одной передачи вместе с основным требованием
3.16/2 BookPairReport confirm Подтверждение цепочки при заданной оговорке об уступке
3.18/1 BookFilingExample corrected Отсутствие акта в исправленной проверке предъявления
3.18/2 BookFilingDeadline timely Проверка своевременности предъявления
3.19/1 BookExaminationNotice immediate Извещение в заданной временной модели
3.19/2 BookExaminationClock clause Условие о продолжительности проверки
3.19/3 BookExaminationBundle robust Устойчивость вывода при вариантах проверки
3.21/1 BookPauseRoute refusal Отказ при непустом списке причин
3.21/2 BookPauseAuthority justified Основания оправданного приостановления
3.21/3 BookPauseGrounds notice_deadline Срок извещения при известном конце проверки
3.21/4 BookPauseCases damages_test Пример возмещения убытков
3.22/2 BookCapLocal limited Ограничение при доказанном отсутствии умысла
3.23/1 BookReleaseFirst possible Возможные первые события прекращения
3.23/2 BookReleaseTests return_test Эффект возврата в заданной последовательности событий
3.23/3 BookReleaseService knowledge_test Осведомлённость в примере уведомления
3.24/1 BookRecoursePayment formula Расчёт возмещения по одной выплате
3.24/2 BookRecourseTests consent Ограничение согласованной или соответствующей условиям частью платежа
3.25/1 BookEarnestAssessment reads Содержание волеизъявления при заданных доказательствах
3.25/2 BookEarnestAssessment reads Подтверждение письменной формы к дате среза
3.25/3 ../Obligations/EarnestMoney presumption Презумпция аванса при положительном платеже и неясном назначении
3.25/4 BookEarnestTests preliminary_test Пример предварительного договора
3.26/2 BookDoubleSymmetry outcomes Задаток и непокрытая часть убытков
3.27/1 BookReserveTests linked Списание по подходящему долгу
3.27/2 BookReserveTests close Остаток к возврату при закрытии фонда в примере
3.27/3 BookReserveBalance priority Влияние порядка уменьшения фонда и зачёта в реконструкции
3.8/1 BookSecurityGapsCore compare Совпадение доступных сумм при солидарном и субсидиарном порядке
3.10/3 BookSecurityGapsCore special Специально установленная сумма заменяет параметры обычного расчёта
3.14/2 BookAutonomySeparate unrelated Иные сведения не меняют требования при неизменных поименованных фактах
3.21/5 BookSecurityGapsCore afterHold Платёж при достижении предела правомерного приостановления без оснований отказа
3.22/1 ../Obligations/IndependentGuarantee exposureBounds Ограничение выплаты остатком гарантии и размером требования
3.26/1 BookDoubleTests standard Возврат 50 при соглашении или невозможности в примере
3.27/4 BookSecurityGapsCore noInterest Ноль начислений при отсутствии условия об этом и корректном журнале
4.1/1 BookPointClaimsTitle sources Сопоставление признаков сделки и законного основания
4.1/2 CessionAdmissionConsistency monetary_title Денежная уступка и нарушение договорного запрета
4.1/3 AssignmentNoticeConsistency last_advice Адресат исполнения по уведомлениям
4.1/4 BookCostsBalance outstanding Остаток дополнительных расходов в реконструкции
4.3/1 BookPointClaimsTitle whole Переход всего остатка при стандартном объёме
4.3/2 BookPortionRatio fraction Точно представимая доля в единицах расчёта
4.3/3 BookPortionTests boundaries Границы делимости в примере
4.4/1 BookPointClaimsTitle outsider Сообщение от постороннего не учитывается как уведомление
4.4/2 BookLettersTrace boundary Последний сообщённый переход при отсутствии следующих уведомлений
4.4/3 BookCessionPapersAdvice combined При состоявшейся договорной уступке каждая непереданная позиция установленного перечня причитается приобретателю соответствующего звена. Учтены дополнительные передачи и неизменность платежей до проверяемых переходов
4.6/1 ../Obligations/StatutoryTransfer intentionalLoss Пример с умышленным причинением ущерба
4.6/2 BookPointClaimsTitle nature Исключение трёх договорных правил при отсутствии специальных отступлений
4.7/1 BookPointClaimsTitle requirements Совместная проверка отсутствия запрета, недостающих согласий и нарушений
4.7/2 BookPointClaimsTitle identity Существенное значение личности и простая декларация в примере
4.7/3 CessionAdmissionConsistency monetary_title Переход денежного требования при нарушении запрета
4.7/4 BookAssentRule rule Сопоставление денежного и неденежного требования в примере
4.7/5 BookAssentTests two Согласие оставшихся участников в примере
4.8/1 BookTriggerDateTests delayedEvidence Установление будущего требования по данным реестра
4.8/2 ../Obligations/FutureClaim scheduledAfterAcquisition Граница перехода по моменту приобретения
4.9/1 BookRecordingExact combined Совмещение нескольких требований к форме
4.9/2 BookRecordingExact registered Регистрация в обычном режиме публичности
4.10/1 BookPointClaimsTerms price Баланс и избыток по встречному предоставлению при известной цене
4.10/2 BookPointClaimsTerms agreed При отсутствии специального закона выбран договорный порядок перехода
4.10/3 BookRemitPool exact Диапазон сумм для передачи при неопределённых поступлениях
4.11/1 BookCessionRiskTests separate В продаже одного требования возврат цены при установленной недействительности и отдельное требование к цеденту по поручительству при неплатеже
4.11/2 BookPointClaimsTerms insufficient Недостаточный объём при двух вариантах обещанной суммы
4.11/3 ../Obligations/AssignmentWarrantyRemedies lossLimitedToAdditionalCost Ограничение потери дополнительными затратами
4.11/4 AssignmentRiskConsistency payment_risk Риск исполнения при нескольких уступках
4.12/1 BookIncomingTwin twin Различение двух способов оформления перевода долга
4.12/2 BookIncomingTests pending Ожидание согласия и уведомления
4.12/3 BookIncomingTests modes Варианты ответственности в предпринимательском примере
4.12/4 BookDebtFormCore referral Для договора двух должников с согласием кредитора решение о переводе воспроизводится через проверку формы цессии при произвольных документах и обычном режиме регистрации
4.14/1 AssumedActConsistency act_result Состояние требований при смене должника в заданном акте
4.14/2 BookPledgedTests status Влияние согласия на обеспечение третьего лица
4.14/3 BookPledgedTests property Судьба имущества при изменении собственника
4.15/1 BookInheritanceTimeline timeline История взыскания в пределах наследственного имущества
4.15/2 ../Obligations/StatutoryDebt Case.ordinaryIgnoresAssents Независимость обычного законного перехода от согласий
5.1/1 ../Obligations/Damages noBreachNoSecondaryDuty Проверка отсутствия вторичной обязанности без нарушения
5.1/2 FullDamagesConsistency full_award Итоговая сумма при полной установленной истории
5.1/3 BookPointLossPrice price Применение специальной даты оценки с момента её наступления
5.1/4 ../Obligations/DamageValuation costsSavedReduceLoss Вычет сэкономленных расходов из дохода в примере
5.1/5 ../Obligations/DamageValuation provedLossNeedsValuation Отсутствие оценки при доказанной потере
5.1/6 BookPointLossPrice threat Начало и окончание угрозы в примере с запретом действия
5.2/1 CoverPriceConsistency difference_result Разница цен при заданных предпосылках замены
5.2/2 BookSpreadTests exact Совместимость наблюдений с одной текущей ценой
5.2/3 BookPointLossPrice repeated Запрет повторного включения статьи ценовой разницы с тем же идентификатором
5.3/1 BookRemedyProbe exact Совпадение результатов двух режимов в модели
5.3/2 ../Obligations/PenaltyRecovery offset_settlement_bounded Зачётная неустойка при заданном ограничении
5.4/1 DefaultInterestConsistency claims_result Проценты по проверяемой истории
5.4/2 ../Obligations/DefaultInterest interestAndUncoveredLoss Сумма процентов и непокрытых убытков
5.4/3 ../Obligations/DefaultInterest episode_partition Разбиение периода на эпизоды
5.4/4 BookTripleOrder penalty Распределение в части неустойки при заданной очередности
5.4/5 BookPointLossPrice compound Согласованное начисление на проценты при двух подтверждённых признаках
5.4/6 ../Obligations/InterestTerms acceptedAwardMeetsFloor Нижняя граница принятой судом суммы как условие расчёта
5.5/1 ../Obligations/PerformanceAfterLiability Matter.improper_keeps Сохранение исполнения при ненадлежащем предоставлении
5.5/2 ../Obligations/PerformanceAfterLiability Matter.total_satisfied Полное неисполнение при покрытой компенсации
5.5/3 ../Obligations/PerformanceAfterLiability releaseEndsOriginalClaim Исключение первоначального требования после освобождения
5.8/1 SubsidiaryBalanceConsistency position_result Сумма субсидиарного требования в заданной истории
5.8/2 BookSecondaryTests overlap Пересечение двух источников прямого удовлетворения
5.8/3 BookPointLossBack notice Влияние предупреждения на сумму регресса в примере
5.8/4 BookPointLossBack independent Специальный порядок без предварительного обращения в примере с долгом 100
5.9/1 LiabilityCapConsistency amount_result Расчёт с учётом предела ответственности
5.9/2 ../Obligations/LiabilityLimits protectedAdvanceClause Защита при заранее установленном ограничении
5.10/1 BookPointLossFault care Два необходимых и достаточных признака положительной оценки заботливости
5.10/2 BookPointLossFault burden Пример с незавершённым и завершённым исследованием доказательств
5.10/3 ../Obligations/Responsibility businessCareAlone Недостаточность одной осмотрительности предпринимателя
5.10/4 BookPointLossFault intent Заранее установленное ограничение при умысле в примере с любым пределом
5.13/1 CreditorFaultConsistency power_and_amount Основание и размер снижения в проверяемой истории
5.13/2 BookMixedRiskTests mandatory Для одной статьи ущерба при доказанном общем вкладе и виновном поведении кредитора одинаковый судебный остаток и платёж дают одинаковое взыскание при вине должника и при предпринимательском риске
5.14/1 ../Obligations/DelayRemedies no_delay_ground Предпосылки обращения к последствиям просрочки
5.14/2 BookPointLossFault premature Отказ с эффектом до начала просрочки
5.14/3 MutualDelayConsistency period_balance Влияние препятствия на отказ по частям исполнения
5.15/1 BookBarrierTests exactInterval Границы периода препятствия
5.15/2 BookPointLossFault wrongSide Исключение неверного ответчика из расчёта убытков
5.15/3 MutualDelayConsistency period_balance Начисления при перекрытии периодов в примере
5.16/1 BookIndemnifyTests contrast Размер возмещения при неполных сведениях о потере
5.16/2 BookPointLossBack noOrder Без судебной корректировки сохраняется расчёт по договору
5.16/3 ../Obligations/Indemnity autonomousClause Независимость условия от судьбы основного договора
5.16/4 BookPointLossBack third Исключение самих участников соглашения из роли третьего лица
5.16/5 BookPointLossBack individual Сопоставление четырёх видов договоров с участием гражданина в примере
6.1/1 BookExtentsTests exactRange Допустимый объём прекращения с учётом делимости
6.1/2 BookPointLossEnd noRecord Отсутствие записи при несовпадении договора, действия или отсутствии даты эффекта
6.1/3 BookPointLossEnd before Отсутствие дополнительного требования до даты его возникновения
6.2/1 PaymentDischargeConsistency remainingClaim_after_credit Требование остатка после зачисления
6.2/2 BookPaperTests attainable Диапазон остатков в зависимости от оспоренной части
6.8/1 ../Obligations/Novation Deed.apply_certified Результат применения проверенного соглашения
6.8/2 ../Obligations/Novation thirdPartyWithoutConsent Обеспечение третьего лица без согласия
6.9/1 ../Obligations/Forgiveness infringedRightsPreventRelease Нарушение прав иных лиц
6.9/2 ForgivenessConsentConsistency reevaluation Повторная оценка согласия по истории
6.10/1 BookImpossibleTests alternatives Альтернативы исполнения при неполных сведениях
6.10/2 BookPointLossEnd risk Влияние вины кредитора в примере с гибелью вещи
6.11/1 ../Obligations/PublicAct legal_alternative Сохранение возможности законного исполнения
6.11/2 BookPointLossEnd retained Сохранение долга при неправомерном поведении должника и пробел при неизвестности в примере
6.11/3 BookEdictTests lifted Отпадение запрета при заданных обстоятельствах
6.12/1 BookMortalTests dual Личные основания прекращения на стороне должника
6.12/2 BookMortalTests flip Сопоставление личных оснований на обеих сторонах"""
claims = {}
proofs = {}
imports = set()
for row in review.splitlines():
    key, module, name, scope = row.split(maxsplit=3)
    path = module + ".lean"
    source = (root / path).read_text().splitlines()
    line, = [i for i, s in enumerate(source, 1) if re.match(rf"^theorem {re.escape(name)}\b", s)]
    assert key not in claims
    mod = module.removeprefix("../") if module.startswith("../") else "Audit/" + module
    imports.add(mod.replace("/", "."))
    namespace = next(s.split()[1] for s in source if s.startswith("namespace "))
    proofs[key] = namespace + "." + name
    claims[key] = f"[{name}]({path}#L{line}) | {scope}"

reports = {}
for line in (root / "SystematicAudit.md").read_text().splitlines():
    match = re.match(r"^\| (\d+) § (\d+) \| .*\[Разбор\]\(([^)]+)\)", line)
    if match:
        section = match[1] + "." + match[2]
        assert section not in reports and (root / match[3].split("#")[0]).is_file()
        reports[section] = match[3]

def loc(s):
    page, line = map(int, s.split(":"))
    return page, line

def entries(s):
    return [] if s == "-" else s.split(",")

out = {}
with (root / "BookText.tsv").open() as f:
    for s, start, end, numbered, nested, decimal in list(csv.reader(f, delimiter="\t"))[1:]:
        points = [(p, str(i)) for i, p in enumerate(entries(numbered), 1)] or [(start, "§")]
        for i, p in enumerate(entries(nested), 1):
            assert loc(points[0][0]) < loc(p) < loc(points[1][0])
            points.append((p, f"1/{i}"))
        if decimal != "-":
            assert s == "2.24" and loc(points[0][0]) < loc(decimal) < loc(points[1][0])
            points.append((decimal, "1.1"))
        assert len(set(p for p, _ in points)) == len(points)
        for p, label in sorted(points, key=lambda pair: loc(pair[0])):
            key = s + "/" + label
            assert key not in out and loc(start) <= loc(p) <= loc(end)
            out[key] = (p, reports[s])
assert len(out) == 272 and len(reports) == 105 and claims.keys() <= out.keys()
assert out.keys() == proofs.keys()
if sys.argv[1:] == ["--index"]:
    for key in out:
        print(key, proofs[key], sep="\t")
    sys.exit()
if sys.argv[1:] == ["--lean"]:
    imports.add("Audit.BookSharedRangeWitness")
    imports.add("Audit.BookJointChoiceCheck")
    imports.add("Audit.BookJointAmountsCheck")
    imports.add("Audit.BookJointFieldsTests")
    imports.add("Audit.BookBasisTests")
    imports.add("Audit.BookEnumerateTests")
    imports.add("Audit.BookDeriveTests")
    imports.add("Audit.BookCoreTests")
    imports.add("Audit.BookWitnessTests")
    imports.add("Audit.BookCurveTests")
    imports.add("Audit.BookReadingCaseTests")
    imports.add("Audit.BookLedgerTests")
    imports.add("Audit.BookProjectionVerdict")
    imports.add("Audit.BookSetoffNoticeOutcome")
    imports.add("Audit.BookSetoffProofGap")
    imports.add("Audit.BookSetoffIntakeDiagnosis")
    imports.add("Audit.BookPositiveFamily")
    imports.add("Audit.BookSyncFull")
    imports.add("Audit.BookCaseKeyGround")
    imports.add("Audit.BookIndemnityExtension")
    imports.add("Audit.BookPriorExample")
    imports.add("Audit.BookApportionOptions")
    imports.add("Audit.BookCellTests")
    imports.add("Audit.BookCitationExample")
    imports.add("Audit.BookBondLimit")
    imports.add("Audit.BookCoincideIntegration")
    imports.add("Audit.BookCoheirIntegration")
    imports.add("Audit.BookRobustIntegration")
    imports.add("Audit.BookProbateIntegration")
    imports.add("Audit.BookPostingsIntegration")
    imports.add("Audit.BookUndueIntegration")
    imports.add("Audit.BookRefundIntegration")
    imports.add("Audit.BookRefundOrderIntegration")
    imports.add("Audit.BookCascadeIntegration")
    imports.add("Audit.BookRefineIntegration")
    imports.add("Audit.BookQuotaIntegration")
    imports.add("Audit.BookReconcileIntegration")
    imports.add("Audit.BookEliminateIntegration")
    imports.add("Audit.BookCoupledActual")
    imports.add("Audit.BookSpectrumAll")
    imports.add("Audit.BookEffectiveCases")
    imports.add("Audit.BookAuthorArchivePrimary")
    imports.add("Audit.BookExpenseLinkConflict")
    imports.add("Audit.BookRecoupWitness")
    imports.add("Audit.BookTransferLogConflict")
    imports.add("Audit.BookReconcileLogExamples")
    imports.add("Audit.BookPayersTiming")
    imports.add("Audit.BookRevisitKnowledge")
    imports.add("Audit.BookDirectionLogCases")
    imports.add("Audit.BookHellyConflict")
    imports.add("Audit.BookLocalGlobalDecision")
    imports.add("Audit.BookZeroBaseProof")
    imports.add("Audit.BookOptionCoverIntake")
    imports.add("Audit.BookForestBoundary")
    imports.add("Audit.BookAnnexAuthor")
    imports.add("Audit.BookFindingArchive")
    imports.add("Audit.BookDoubtComplete")
    imports.add("Audit.BookLossRange")
    imports.add("Audit.BookShareHistory")
    imports.add("Audit.BookSameData")
    imports.add("Audit.BookInsideCase")
    imports.add("Audit.BookAfterCutOrder")
    imports.add("Audit.BookEditionsEvidence")
    imports.add("Audit.BookNetReceipts")
    imports.add("Audit.BookAcrossPayments")
    imports.add("Audit.BookAcrossWitness")
    imports.add("Audit.BookManyCompact")
    imports.add("Audit.BookFilingIntersection")
    imports.add("Audit.BookCutJoint")
    imports.add("Audit.BookCutPartial")
    imports.add("Audit.BookPointBank")
    imports.add("Audit.BookClaimCases")
    imports.add("Audit.BookClaimDefence")
    imports.add("Audit.BookClaimSeriesTests")
    imports.add("Audit.BookClaimPrecision")
    imports.add("Audit.BookClaimExposure")
    imports.add("Audit.BookClaimCausation")
    imports.add("Audit.BookClaimRevision")
    imports.add("Audit.BookClaimFrameFamily")
    imports.add("Audit.BookClaimCessionTests")
    imports.add("Audit.BookClaimTwoTests")
    imports.add("Audit.BookClaimPartialTests")
    imports.add("Audit.BookClaimChannelsTests")
    imports.add("Audit.BookClaimMixedTests")
    imports.add("Audit.BookClaimMixedUnits")
    imports.add("Audit.BookClaimRationalFraction")
    imports.add("Audit.BookClaimSetoffTests")
    imports.add("Audit.BookClaimBookTests")
    imports.add("Audit.BookClaimBookDates")
    imports.add("Audit.BookClaimBookModel")
    imports.add("Audit.BookClaimHistoryModel")
    imports.add("Audit.BookClaimCreditsModel")
    imports.add("Audit.BookClaimConcurrentTests")
    imports.add("Audit.BookClaimSelectionTests")
    imports.add("Audit.BookClaimPolicyModel")
    imports.add("Audit.BookClaimPolicyCompletion")
    imports.add("Audit.BookClaimReleaseModel")
    imports.add("Audit.BookClaimReleaseGuard")
    imports.add("Audit.BookClaimReplayTests")
    imports.add("Audit.BookClaimMutualTests")
    imports.add("Audit.BookClaimMutualBridge")
    imports.add("Audit.BookClaimLimit")
    imports.add("Audit.BookClaimOrderJoint")
    imports.add("Audit.BookDiagnosisActual")
    imports.add("Audit.BookDiagnosisResult")
    imports.add("Audit.BookDiagnosisPositiveTests")
    imports.add("Audit.BookDiagnosisRequests")
    imports.add("Audit.BookDiagnosisPartial")
    imports.add("Audit.BookLifeReview")
    imports.add("Audit.BookRepriceTests")
    imports.add("Audit.BookEarlySaleTests")
    imports.add("Audit.BookDatedRebuild")
    imports.add("Audit.BookProceedsRevenue")
    imports.add("Audit.BookSettledDecision")
    imports.add("Audit.BookNoticeCoverage")
    imports.add("Audit.BookAwardComplete")
    imports.add("Audit.BookSellerComplete")
    imports.add("Audit.BookLodgeClaimsComplete")
    imports.add("Audit.BookLodgeScaleComplete")
    imports.add("Audit.BookJointRecordsComplete")
    imports.add("Audit.BookRuleClosureComplete")
    imports.add("Audit.BookSourceOrdersComplete")
    imports.add("Audit.BookSharedSourcesComplete")
    imports.add("Audit.BookAuthorSourcesComplete")
    imports.add("Audit.BookRepairPaired")
    imports.add("Audit.BookRemedyRegisterComplete")
    imports.add("Audit.BookChoiceGroupsTogether")
    imports.add("Audit.BookPrioritySheetComplete")
    imports.add("Audit.BookNamedBondComplete")
    imports.add("Audit.BookPactRegisterComplete")
    imports.add("Audit.BookCostRegisterComplete")
    imports.add("Audit.BookActRegisterComplete")
    imports.add("Audit.BookPartRegisterComplete")
    imports.add("Audit.BookReceiveRegisterComplete")
    imports.add("Audit.BookThirdRegisterComplete")
    imports.add("Audit.BookTermRegisterComplete")
    imports.add("Audit.BookEarlyRegisterComplete")
    imports.add("Audit.BookSiteRegisterComplete")
    imports.add("Audit.BookFXRegisterComplete")
    imports.add("Audit.BookYieldRegisterComplete")
    imports.add("Audit.BookLivingRegisterComplete")
    imports.add("Audit.BookQueuePeriodsComplete")
    imports.add("Audit.BookElectionCourseComplete")
    imports.add("Audit.BookSharedMatrixComplete")
    imports.add("Audit.BookSolidaryCutsComplete")
    imports.add("Audit.BookRecourseCutsComplete")
    imports.add("Audit.BookCreditorCutsComplete")
    imports.add("Audit.BookDepositCutsComplete")
    imports.add("Audit.BookTriggerCutsComplete")
    imports.add("Audit.BookExchangeCutsComplete")
    imports.add("Audit.BookAccessoryCutsComplete")
    imports.add("Audit.BookPenaltyCutsComplete")
    imports.add("Audit.BookSuretyCutsComplete")
    imports.add("Audit.BookSubrogCutsComplete")
    imports.add("Audit.BookWarningCutsComplete")
    imports.add("Audit.BookDischargeCutsComplete")
    imports.add("Audit.BookPromiseCutsComplete")
    imports.add("Audit.BookAutonomyCutsComplete")
    imports.add("Audit.BookRevokeCutsComplete")
    imports.add("Audit.BookPairCutsComplete")
    imports.add("Audit.BookDispatchCutsComplete")
    imports.add("Audit.BookReviewCutsComplete")
    imports.add("Audit.BookPauseCutsComplete")
    imports.add("Audit.BookCloseCutsComplete")
    imports.add("Audit.BookEarnestCutsComplete")
    imports.add("Audit.BookAssetCutsComplete")
    imports.add("Audit.BookPaperCutsComplete")
    imports.add("Audit.BookAssentCutsComplete")
    imports.add("Audit.BookDateCutsComplete")
    imports.add("Audit.BookPriceCutsComplete")
    imports.add("Audit.BookRiskCutsComplete")
    imports.add("Audit.BookIncomingCutsComplete")
    imports.add("Audit.BookPackageCutsComplete")
    imports.add("Audit.BookLossCutsComplete")
    imports.add("Audit.BookBalanceCutsComplete")
    imports.add("Audit.BookFaultCutsComplete")
    imports.add("Audit.BookEndCutsComplete")
    imports.add("Audit.BookJointTheoryHistories")
    imports.add("Audit.BookCoercionTests")
    imports.add("Audit.BookDiagnosisTest")
    for mod in sorted(imports):
        print("import", mod)
    def pair(items):
        if len(items) == 1:
            return "(@" + items[0] + ")"
        mid = len(items) // 2
        return "(And.intro " + pair(items[:mid]) + " " + pair(items[mid:]) + ")"
    print("set_option maxHeartbeats 0")
    core = ["BookSemantic.nonempty", "BookSemantic.joint105", "BookSharedHistory.pairwise",
            "BookSharedRange.shared105", "BookSharedRange.populated", "BookSharedRange.unique105",
            "BookJointChoice.exact105", "BookJointChoice.authorized", "BookJointChoice.certificate",
            "BookJointChoice.minimalFailure", "BookJointChoice.triple",
            "BookJointAmounts.finite105", "BookJointAmounts.failure105", "BookJointAmounts.decide105",
            "BookJointAmounts.triple105", "BookJointAmounts.computed",
            "BookJointFields.fields105", "BookJointFields.conflict105", "BookJointFields.product105",
            "BookJointFields.finiteExtras", "BookJointFields.scan105", "BookJointFields.decideAll",
            "BookJointFields.five105",
            "BookBasis.anchor105", "BookBasis.finite105", "BookBasis.common_exact", "BookBasis.archive105",
            "BookBasis.local_archive", "BookBasis.candidates_exact", "BookBasis.obstruction",
            "BookBasis.sharp105", "BookBasis.coupled105",
            "BookEnumerate.exact_outcomes", "BookEnumerate.build_exact", "BookEnumerate.inspect105",
            "BookEnumerate.roots105", "BookEnumerate.anyKeys", "BookEnumerate.supply_exists",
            "BookEnumerate.filed_limit", "BookEnumerate.omitted",
            "BookDerive.total", "BookDerive.sound", "BookDerive.certified105", "BookDerive.exact105",
            "BookDerive.review105", "BookDerive.decide105", "BookDerive.canonical105",
            "BookCore.diagnosis", "BookCore.located", "BookCore.necessary", "BookCore.clear105",
            "BookCore.distinct", "BookCore.plural", "BookCore.triple",
            "BookWitness.no_false", "BookWitness.clean_of_works", "BookWitness.sarbash105",
            "BookWitness.screen_exact", "BookWitness.bounds105", "BookWitness.executable105",
            "BookCurve.extend", "BookCurve.recover", "BookCurve.checked", "BookCurve.all_values",
            "BookCurve.ambiguity", "BookCurve.both_extremes", "BookCurve.answer_exact",
            "BookCurve.together_exact", "BookCurve.outside_gap",
            "BookWitness.perReading", "BookReadingCase.joint105", "BookReadingCase.compatible105",
            "BookReadingCase.exact105", "BookReadingCase.inhabited", "BookReadingCase.separate",
            "BookLedger.every", "BookLedger.unique105", "BookLedger.single105", "BookLedger.identify",
            "BookLedger.joint105", "BookLedger.compatible105", "BookLedger.inhabited", "BookLedger.exact105",
            "BookLedger.gap105", "BookLedger.generate", "BookLedger.enumerate105", "BookLedger.options_exact",
            "BookLedger.no_gap",
            "BookProjection.compute_exact", "BookProjection.registry105", "BookProjection.enough105",
            "BookProjection.scope105", "BookProjection.single105", "BookProjection.verdict105",
            "BookProjection.values105", "BookProjection.trial_exact", "BookProjection.omission",
            "BookSetoffNotice.journal", "BookSetoffNotice.coincident", "BookSetoffNotice.uncertain",
            "BookSetoffNotice.joint", "BookSetoffNotice.same_instant", "BookSetoffNotice.missing",
            "BookSetoffNotice.source", "BookSetoffNotice.linked_rows", "BookSetoffNotice.common105",
            "BookSetoffNotice.forced105", "BookSetoffNotice.attainable105",
            "BookSetoffNotice.independent105", "BookSetoffNotice.distinct105",
            "BookSetoffProof.documented", "BookSetoffProof.clean", "BookSetoffProof.joint",
            "BookSetoffProof.compatible", "BookSetoffProof.diagnostic", "BookSetoffProof.all_reviews",
            "BookSetoffProof.register", "BookSetoffProof.explicit_gap", "BookSetoffProof.nonempty",
            "BookSetoffIntake.supported_exact", "BookSetoffIntake.unique_index", "BookSetoffIntake.check105",
            "BookSetoffIntake.world105", "BookSetoffIntake.rows105", "BookSetoffIntake.any_import",
            "BookSetoffIntake.mismatch", "BookSetoffIntake.infinite105", "BookSetoffIntake.split105",
            "BookSetoffIntake.clash105", "BookSetoffIntake.diagnosis105",
            "BookPositive.check_exact", "BookPositive.conservative105", "BookPositive.all_rows",
            "BookPositive.balance", "BookPositive.positive", "BookPositive.earlier", "BookPositive.live105",
            "BookPositive.replace_iff", "BookPositive.transfer105", "BookPositive.witness105",
            "BookPositive.joint105", "BookPositive.compatible105", "BookPositive.list_exact", "BookPositive.any_file105",
            "BookPositive.family105", "BookPositive.time_exact", "BookPositive.ledger_exact",
            "BookSync.actual_row", "BookSync.unique105", "BookSync.system_iff", "BookSync.list_exact",
            "BookSync.diagnosis105", "BookSync.sound", "BookSync.separation", "BookSync.court105",
            "BookSync.independent_conflict", "BookSync.complete_rows", "BookSync.fill_packet",
            "BookSync.fill_sheet", "BookSync.complete105", "BookSync.check105", "BookSync.full_infinite",
            "BookSync.recompute", "BookSync.original_effects", "BookSync.amounts", "BookSync.changed",
            "BookCaseKey.trace", "BookCaseKey.origin", "BookCaseKey.register_iff", "BookCaseKey.unique105",
            "BookCaseKey.full_iff", "BookCaseKey.preserves", "BookCaseKey.common105", "BookCaseKey.inherited",
            "BookCaseKey.list_exact", "BookCaseKey.distinct105", "BookCaseKey.merged105", "BookCaseKey.separation",
            "BookCaseKey.court_preserved", "BookCaseKey.difference105", "BookCaseKey.compare105",
            "BookCaseKey.from_receipt", "BookCaseKey.till_proof", "BookCaseKey.document105", "BookCaseKey.exact105",
            "BookIndemnity.exact105", "BookIndemnity.witness105", "BookIndemnity.list_exact",
            "BookIndemnity.amounts105", "BookIndemnity.no_double105", "BookIndemnity.counterexample",
            "BookIndemnity.infinite105", "BookIndemnity.infinite_report", "BookIndemnity.extension105",
            "BookPrior.exact105", "BookPrior.balance105", "BookPrior.replay", "BookPrior.examples",
            "BookApportion.exact105", "BookApportion.extension105", "BookApportion.bounds105",
            "BookApportion.receipts105", "BookApportion.exists105", "BookApportion.interval105",
            "BookApportion.sample_options",
            "BookCell.exact105", "BookCell.refine105", "BookCell.options_exact", "BookCell.conflict",
            "BookCell.threshold", "BookCell.forced_pair", "BookCell.invalid", "BookCell.reassign",
            "BookCell.sample_values",
            "BookCitation.exact105", "BookCitation.diagnose_exact", "BookCitation.minimal105",
            "BookCitation.core_iff", "BookCitation.issue_exact", "BookCitation.not_found",
            "BookCitation.gap105", "BookCitation.gap_example", "BookCitation.sample_iff",
            "BookBond.no_self", "BookBond.representation", "BookBond.parties_distinct",
            "BookBond.continuing", "BookBond.history", "BookBond.counterexample", "BookBond.exact105",
            "BookBond.accessory", "BookBond.no_empty_security",
            "BookCoincide.faith_iff", "BookCoincide.succession", "BookCoincide.creditor",
            "BookCoincide.sole", "BookCoincide.findings", "BookCoincide.literal_exact",
            "BookCoincide.actual", "BookCoincide.registration", "BookCoincide.ordinary",
            "BookCoincide.shares", "BookCoincide.combined", "BookCoincide.together105",
            "BookCoheir.File.origin", "BookCoheir.File.scan_exact", "BookCoheir.realizable",
            "BookCoheir.individual_exact", "BookCoheir.range_exact", "BookCoheir.sequence",
            "BookCoheir.remaining", "BookCoheir.paid_exact", "BookCoheir.interval_exact",
            "BookCoheir.controls", "BookCoheir.rejected", "BookCoheir.joint105",
            "BookRobust.one_plan", "BookRobust.common_rights", "BookRobust.individual_common",
            "BookRobust.solve_exact", "BookRobust.two_limits", "BookRobust.uniform105",
            "BookProbate.plan_exact", "BookProbate.read105", "BookProbate.exists105",
            "BookProbate.request105", "BookProbate.original105", "BookProbate.identified",
            "BookProbate.same_amount", "BookProbate.unpriced", "BookProbate.impossible",
            "BookPostings.plan_exact", "BookPostings.answer105", "BookPostings.exact105",
            "BookPostings.audited105", "BookPostings.forced105", "BookPostings.chain105",
            "BookPostings.ambiguous105", "BookPostings.excess", "BookPostings.not_fresh",
            "BookUndue.nonexistent", "BookUndue.review_exact", "BookUndue.balance_exact",
            "BookUndue.reversed", "BookUndue.no_double", "BookUndue.reconcile",
            "BookUndue.joint105", "BookUndue.distinct105", "BookUndue.witness105",
            "BookRefund.audit_exact", "BookRefund.combined", "BookRefund.fully_used",
            "BookRefund.merge_exact", "BookRefund.solve_exact", "BookRefund.collision",
            "BookRefund.joint105", "BookRefund.witness105", "BookRefund.impossible105",
            "BookRefundOrder.applicable", "BookRefundOrder.assign_exact", "BookRefundOrder.proof_exact",
            "BookRefundOrder.balances", "BookRefundOrder.unique_pair", "BookRefundOrder.selection",
            "BookRefundOrder.exact105", "BookRefundOrder.witness105", "BookRefundOrder.distinction",
            "BookCascade.allocation", "BookCascade.first_fault", "BookCascade.attainable",
            "BookCascade.order_witness", "BookCascade.posted", "BookCascade.unique_selected",
            "BookCascade.exact105", "BookCascade.result105", "BookCascade.witness105",
            "BookRefine.finite", "BookRefine.all_prefixes", "BookRefine.original",
            "BookRefine.independent", "BookRefine.scaled105",
            "BookQuota.criterion", "BookQuota.unique_iff", "BookQuota.safe",
            "BookQuota.symmetry_gap", "BookQuota.same_end", "BookQuota.quota105",
            "BookReconcile.exhaustive", "BookReconcile.solve_exact", "BookReconcile.ambiguous",
            "BookReconcile.resolvable", "BookReconcile.reconcile105", "BookReconcile.verdict105",
            "BookEliminate.correct", "BookEliminate.all_archives", "BookEliminate.finite_archive",
            "BookEliminate.incompatible", "BookEliminate.dynamic105", "BookEliminate.local105",
            "BookEliminate.frozen_pair105", "BookEliminate.actual105",
            "BookCoupled.dynamic", "BookCoupled.components105", "BookCoupled.bounded105",
            "BookCoupled.separation105", "BookCoupled.decision105", "BookCoupled.actual105",
            "BookSpectrum.finite_projection", "BookSpectrum.no_uniform_list", "BookSpectrum.thin_exact",
            "BookSpectrum.finite_bases", "BookSpectrum.preserve105", "BookSpectrum.joint105",
            "BookSpectrum.summary105", "BookSpectrum.screened105",
            "BookEffective.projection105", "BookEffective.amounts105", "BookEffective.decide105",
            "BookEffective.noFiniteOracle", "BookEffective.criterion",
            "BookEffective.pairwise105", "BookEffective.casePairs", "BookEffective.sarbashBoth",
            "BookAuthorArchive.workFields", "BookAuthorArchive.exact105", "BookAuthorArchive.earlier",
            "BookAuthorArchive.disjoint", "BookAuthorArchive.run_exact", "BookAuthorArchive.all_journals",
            "BookAuthorArchive.gap", "BookAuthorArchive.authorPairs",
            "BookExpenseLink.unresolved", "BookExpenseLink.cost_iff", "BookExpenseLink.conserved",
            "BookExpenseLink.link_iff", "BookExpenseLink.exact105", "BookExpenseLink.check_exact",
            "BookExpenseLink.complete", "BookExpenseLink.separate", "BookExpenseLink.incompatible",
            "BookRecoup.observed", "BookRecoup.run_iff", "BookRecoup.exact105", "BookRecoup.check_exact",
            "BookRecoup.conserved", "BookRecoup.final_date_matters", "BookRecoup.isolated",
            "BookRecoup.withHistory", "BookRecoup.realize", "BookRecoup.no_excess",
            "BookTransferLog.coverage", "BookTransferLog.unchanged", "BookTransferLog.fromAccount",
            "BookTransferLog.exact105", "BookTransferLog.conserved", "BookTransferLog.funded",
            "BookTransferLog.timing", "BookTransferLog.recorded", "BookTransferLog.zero_id",
            "BookTransferLog.obstruction", "BookTransferLog.rejected", "BookTransferLog.diagnosis", "BookTransferLog.excludes",
            "BookReconcileLog.rejection", "BookReconcileLog.separate", "BookReconcileLog.allTimes",
            "BookReconcileLog.sameAssessment", "BookReconcileLog.replayAssessment",
            "BookReconcileLog.ignoreAssessment", "BookReconcileLog.idempotent", "BookReconcileLog.exact105",
            "BookReconcileLog.reduce105", "BookReconcileLog.agreement", "BookReconcileLog.divergence",
            "BookPayers.room", "BookPayers.fixed_iff", "BookPayers.test_iff", "BookPayers.mixed",
            "BookPayers.order_iff", "BookPayers.byRank", "BookPayers.every105", "BookPayers.competing",
            "BookPayers.inspect_iff", "BookPayers.dated105", "BookPayers.search105", "BookPayers.automatic",
            "BookPayers.certified105", "BookPayers.paid_matters", "BookPayers.simultaneous",
            "BookPayers.later", "BookPayers.payers", "BookPayers.ambiguous_now", "BookPayers.named_alignment",
            "BookRevisit.restrict", "BookRevisit.clear_iff", "BookRevisit.exact_ceiling",
            "BookRevisit.check_iff", "BookRevisit.diagnoses", "BookRevisit.revised105",
            "BookRevisit.path105", "BookRevisit.preserved105", "BookRevisit.paths_differ",
            "BookRevisit.outcomes", "BookRevisit.must_iff", "BookRevisit.together",
            "BookRevisit.archive_iff", "BookRevisit.unseen", "BookRevisit.future_zero",
            "BookDirectionLog.designated", "BookDirectionLog.replay_iff", "BookDirectionLog.solve_iff",
            "BookDirectionLog.unique", "BookDirectionLog.fixed", "BookDirectionLog.extend_iff",
            "BookDirectionLog.feasible", "BookDirectionLog.reserved", "BookDirectionLog.bank_iff",
            "BookDirectionLog.change", "BookDirectionLog.paidTwice",
            "BookHelly.criterion", "BookHelly.obstruction", "BookHelly.local105",
            "BookHelly.intervals105", "BookHelly.triples105", "BookHelly.sharp105", "BookHelly.noOperator",
            "BookHelly.run105", "BookHelly.negative", "BookHelly.witness",
            "BookLocalGlobal.characterization", "BookLocalGlobal.joint", "BookLocalGlobal.diagnose",
            "BookLocalGlobal.generated", "BookLocalGlobal.extension", "BookLocalGlobal.fixed_write",
            "BookLocalGlobal.build", "BookLocalGlobal.certified_iff", "BookLocalGlobal.complete",
            "BookLocalGlobal.fails", "BookLocalGlobal.replace", "BookLocalGlobal.fixedCount",
            "BookLocalGlobal.variableCount", "BookLocalGlobal.range105", "BookLocalGlobal.author",
            "BookLocalGlobal.jointly", "BookLocalGlobal.op_iff", "BookLocalGlobal.table105",
            "BookZeroBase.visible", "BookZeroBase.hidden", "BookZeroBase.checked_iff",
            "BookZeroBase.boundary", "BookZeroBase.preserved", "BookZeroBase.observed",
            "BookZeroBase.difference", "BookZeroBase.coherent",
            "BookOptionCover.reduce105", "BookOptionCover.search105", "BookOptionCover.static105",
            "BookOptionCover.table105", "BookOptionCover.fields105", "BookOptionCover.decide105",
            "BookOptionCover.ready105", "BookOptionCover.intake105", "BookOptionCover.requested105", "BookOptionCover.review105",
            "BookForest.tree", "BookForest.forest", "BookForest.independent", "BookForest.unbounded",
            "BookForest.archive105", "BookForest.journals105", "BookForest.check105",
            "BookForest.broken", "BookForest.delayed",
            "BookAnnex.recovery", "BookAnnex.appearance", "BookAnnex.missing", "BookAnnex.assessed",
            "BookAnnex.noDuplication", "BookAnnex.exact105", "BookAnnex.check_exact",
            "BookAnnex.author105", "BookAnnex.exists_iff", "BookAnnex.mixed",
            "BookFinding.same_iff", "BookFinding.consensus", "BookFinding.fold", "BookFinding.clash_iff",
            "BookFinding.invariant", "BookFinding.recovered", "BookFinding.separate", "BookFinding.cut",
            "BookFinding.award_iff", "BookFinding.archive_iff", "BookFinding.future", "BookFinding.repeated",
            "BookDoubt.held_iff", "BookDoubt.sequence", "BookDoubt.laterConfirmed", "BookDoubt.laterRejected",
            "BookDoubt.preserved", "BookDoubt.range105", "BookDoubt.revisedFields", "BookDoubt.revised105",
            "BookDoubt.complete105", "BookDoubt.primary105", "BookDoubt.instance105", "BookDoubt.test105", "BookLossRange.dated_iff", "BookLossRange.realized", "BookLossRange.rejected_iff", "BookShareHistory.joint105", "BookShareHistory.exact105", "BookShareHistory.gap105", "BookShareHistory.across105", "BookShareHistory.clash", "BookShareHistory.forced", "BookSameData.different", "BookSameData.bothDays", "BookSameData.joint105", "BookSameData.decision105", "BookSameData.all105", "BookSameData.live", "BookSameData.fixedAward",
            "BookInside.family", "BookInside.identical", "BookInside.suit_exact", "BookInsideCase.bindAll",
            "BookInsideCase.same105", "BookInsideCase.decision105", "BookInsideCase.joint105", "BookInsideCase.example105",
            "BookAfterCut.original", "BookAfterCut.history", "BookAfterCut.exact", "BookAfterCutTransfer.transfer",
            "BookAfterCutCase.joint105", "BookAfterCutCase.decision105", "BookAfterCutCase.all105", "BookAfterCutCase.balance105",
            "BookAfterCutOrder.answer", "BookAfterCutOrder.live", "BookAfterCutOrder.split105",
            "BookEditions.latest", "BookEditions.sandwich", "BookEditionsCase.interval105", "BookEditionsCase.gap105",
            "BookEditionsCase.all105", "BookEditionsCase.decision105", "BookEditionsTests.middle", "BookEditionsTests.live",
            "BookEditionsEvidence.invariant105", "BookEditionsEvidence.distinction",
            "BookPaths.joint105", "BookPaths.interval105", "BookPaths.conflict105", "BookPaths.least",
            "BookPaths.pairsPass", "BookPaths.chained", "BookPaths.decision105", "BookPaths.rejects",
            "BookNetReceipts.conservation", "BookNetReceipts.posted", "BookNetReceipts.invariant",
            "BookNetReceipts.joint105", "BookNetReceipts.example105",
            "BookAcrossPayments.move", "BookAcrossPayments.joint105", "BookAcrossPayments.interval105",
            "BookAcrossPayments.width105", "BookAcrossPayments.gap105", "BookAcrossPayments.decision105",
            "BookAcrossPayments.unique105", "BookAcrossPayments.different", "BookAcrossPayments.exhaustive",
            "BookAcrossPayments.priority105", "BookAcrossPayments.six105",
            "BookAcrossWitness.freely", "BookAcrossWitness.endpoints105", "BookAcrossWitness.separation105",
            "BookManyPayments.many105", "BookManyPayments.extend105", "BookManyPayments.conflict105",
            "BookManySolver.bands105", "BookManySolver.decision105", "BookManySolver.compatible105",
            "BookManyExamples.choices", "BookManyExamples.minimal", "BookManyModel.gap105",
            "BookManyModel.all105", "BookManyModel.live", "BookManyModel.anyThree", "BookManyModel.apart",
            "BookManySolver.sameReport", "BookManySolver.sameCompatible",
            "BookManyCompact.compact105", "BookManyCompact.finiteConflict105",
            "BookAfterCutTransfer.transferAll", "BookAcrossPayments.moveAll", "BookFilingIdentity.compress",
            "BookFilingIdentity.refined", "BookFilingFamily.all105", "BookFilingFamily.gap105",
            "BookFilingUnits.coverage", "BookFilingUnits.union105", "BookFilingIntersection.allUnits105",
            "BookFilingIntersection.invariant", "BookFilingIntersection.collision105", "BookFilingIntersection.payment",
            "BookCutPosition.endpoints", "BookCutPosition.exactChoice", "BookCutPosition.missed",
            "BookCutJoint.joint105", "BookCutJoint.scan105", "BookCutJoint.orderMatters", "BookCutJoint.hole",
            "BookCutPartial.possible", "BookCutPartial.partial105", "BookCutPartial.unchanged", "BookCutPartial.evidenceChanges",
            "BookCutPartial.uniform105", "BookCutPartial.witness105",
            "BookPointLinks.breach_iff", "BookPointLinks.stable", "BookPointLinks.report", "BookPointLinks.review_iff",
            "BookPointLinks.cases105", "BookPointBank.classify", "BookPointBank.joint105", "BookPointBank.witness105",
            "BookClaimOpening.accepted_iff", "BookClaimOpening.claims", "BookClaimOpening.valid_iff",
            "BookClaimPosting.exact_versions", "BookClaimPosting.conserved", "BookClaimPosting.simultaneous",
            "BookClaimReview.exact", "BookClaimReview.impossible", "BookClaimBank.joint105",
            "BookClaimBank.alternatives105", "BookClaimCases.witness105",
            "BookClaimDefence.result_exact", "BookClaimDefence.extend", "BookClaimDefence.all105",
            "BookClaimDefence.witness105", "BookClaimDefence.outsider", "BookClaimDefence.defence_matters",
            "BookClaimDivision.exact", "BookClaimDivision.reasons", "BookClaimJournal.run_iff",
            "BookClaimJournal.failure", "BookClaimJournal.conservation", "BookClaimPortions.verdict_exact",
            "BookClaimSeries.joint105", "BookClaimPriority.overstatement", "BookClaimSeriesTests.witness105", "BookClaimScale.complete", "BookClaimScale.independent",
            "BookClaimPrecision.joint105", "BookClaimPrecision.unique105", "BookClaimPrecision.witness105", "BookClaimSecurity.endRule", "BookClaimSecurity.accounts",
            "BookClaimCause.settled", "BookClaimCause.reuse", "BookClaimExposure.joint105",
            "BookClaimExposure.kept_iff", "BookClaimExposure.witness105", "BookClaimCausation.recompute",
            "BookClaimCausation.unchanged", "BookClaimCausation.interval", "BookClaimCausation.witness105", "BookClaimRevisedCosts.costs",
            "BookClaimRevisedBank.unique", "BookClaimRevisedPlan.range105", "BookClaimRevisedArchive.transfer",
            "BookClaimRevisedEvidence.collision", "BookClaimRevision.joint105", "BookClaimRevision.witness105",
            "BookClaimRevision.recover_iff", "BookClaimFrame.only", "BookClaimFrameRows.changeChoices",
            "BookClaimFrameArchive.matchAll", "BookClaimFramePair.existsUnique", "BookClaimFramePair.undo",
            "BookClaimFrameOriginal.keep", "BookClaimFrameJoint.witness105", "BookClaimFrameFamily.family105",
            "BookClaimFrameFamily.check_iff", "BookClaimFrameFamily.witness105",
            "BookClaimCessionLedger.account", "BookClaimCessionJoint.classify", "BookClaimCessionJoint.unique",
            "BookClaimCessionTests.witness105",
            "BookClaimRecipients.same", "BookClaimRecipients.unchanged", "BookClaimTwoJoint.criterion",
            "BookClaimTwoTests.witness105",
            "BookClaimPartial.exact", "BookClaimPartialLots.iff_trace", "BookClaimPartialJoint.criterion",
            "BookClaimPartialTests.witness105",
            "BookClaimChannels.correct", "BookClaimChannelsSplit.split_iff", "BookClaimChannelsJoint.criterion",
            "BookClaimChannelsTests.witness105",
            "BookClaimMixedDate.split_iff", "BookClaimMixedRun.exact", "BookClaimMixedJoint.criterion", "BookClaimMixedTests.ambiguity",
            "BookClaimMixedTests.witness105",
            "BookClaimChannelScale.enough", "BookClaimMixedPrecision.exact", "BookClaimMixedStable.stable", "BookClaimMixedUnits.example105",
            "BookClaimMixedUnits.witness105",
            "BookClaimRational.Data.interval", "BookClaimRationalCheck.sound", "BookClaimRationalNormalize.exact", "BookClaimRationalTests.witness105",
            "BookClaimRationalFraction.witness105",
            "BookClaimSetoff.verify", "BookClaimSetoffCredit.possible", "BookClaimSetoffJoint.classify", "BookClaimSetoffJoint.canClose",
            "BookClaimSetoffTests.witness105",
            "BookClaimBook.identity", "BookClaimBookParts.safe", "BookClaimBookCheck.reconcile",
            "BookClaimBookTests.witness105",
            "BookClaimBookDates.timing", "BookClaimBookDates.unchanged",
            "BookClaimBookDates.strictOutcome",
            "BookClaimBookModel.joint", "BookClaimBookModel.unique",
            "BookClaimBookModel.exactDomain",
            "BookClaimHistoryModel.joint", "BookClaimHistoryModel.uniqueResult",
            "BookClaimHistoryModel.domain",
            "BookClaimCreditsModel.joint", "BookClaimCreditsModel.uniqueResult",
            "BookClaimCreditsModel.domain",
            "BookClaimConcurrentJoint.joint", "BookClaimConcurrentPayment.same",
            "BookClaimConcurrentTests.witness",
            "BookClaimSelectionTests.joint", "BookClaimSelectionCheck.agree",
            "BookClaimSelectionTests.witness",
            "BookClaimPolicyModel.joint", "BookClaimPolicyTests.joint",
            "BookClaimPolicyModel.domain", "BookClaimPolicyModel.unique", "BookClaimPolicyCompletion.unanimous",
            "BookClaimReleaseModel.witness105", "BookClaimReleaseModel.closed",
            "BookClaimReleaseGuard.requiresIntact", "BookClaimReleaseGuard.preserveBuyer",
            "BookClaimReplayTests.witness105", "BookClaimReplayTests.restore",
            "BookClaimReplayChain.direct", "BookClaimReplayTests.unique",
            "BookClaimMutualTests.witness105", "BookClaimMutualTests.unique",
            "BookClaimMutualTests.disagreement", "BookClaimMutualPair.localNames",
            "BookClaimMutualTie.collision", "BookClaimMutualTie.shifted",
            "BookClaimMutualReview.openQuestion", "BookClaimMutualReview.stable",
            "BookClaimMutualBridge.witness105", "BookClaimMutualBridge.unique",
            "BookClaimMutualSecurity.preservedExactly", "BookClaimMutualBridge.exampleCase",
            "BookClaimLimit.witness105", "BookClaimLimit.unique", "BookClaimLimit.examples",
            "BookClaimLimit.monotone", "BookClaimLimit.noTransfer",
            "BookClaimOrderJoint.witness105", "BookClaimOrderJoint.unique",
            "BookClaimOrderJoint.withArchive", "BookClaimOrderJoint.examples",
            "BookClaimOrder.invariant", "BookClaimOrder.unrestricted", "BookClaimOrder.refineOrder",
            "BookClaimOrder.disputed_iff", "BookClaimOrder.impossible_iff",
            "BookDiagnosis.simultaneous", "BookDiagnosis.histories", "BookDiagnosis.indispensable",
            "BookDiagnosis.diagnosis105", "BookDiagnosis.Bank.test_iff", "BookDiagnosis.Bank.arbitrary",
            "BookDiagnosis.Bank.gap", "BookDiagnosis.Bank.outside", "BookDiagnosis.Actual.sample105",
            "BookDiagnosis.Actual.bankComparison", "BookDiagnosis.Actual.covered105",
            "BookDiagnosis.Docket.minimal105", "BookDiagnosis.Docket.trial105",
            "BookDiagnosis.Inside.seed_iff", "BookDiagnosis.Inside.covers",
            "BookDiagnosis.Result.allGroups", "BookDiagnosis.Result.onlyConflict",
            "BookDiagnosis.Result.executable", "BookDiagnosis.Result.certificate",
            "BookDiagnosis.Filing.faithful105", "BookDiagnosis.Filing.certificate105",
            "BookDiagnosis.Filing.exactRange", "BookDiagnosis.Positive.reduced",
            "BookDiagnosis.Positive.faithful", "BookDiagnosis.Positive.range",
            "BookDiagnosis.Positive.executable",
            "BookDiagnosis.Filing.joint_iff", "BookDiagnosis.Filing.pairwise",
            "BookDiagnosis.Filing.finite", "BookDiagnosis.Positive.together_iff",
            "BookDiagnosis.Positive.batch_iff",
            "BookDiagnosis.Filing.calculated", "BookDiagnosis.Filing.changes",
            "BookDiagnosis.Filing.partial105", "BookDiagnosis.Filing.posted105",
            "BookDiagnosis.Filing.instance500", "BookDiagnosis.Filing.actual105",
            "BookLife.exact105", "BookDiagnosis.Positive.identical_iff", "BookDiagnosis.Positive.staged_iff",
            "BookLife.strict_iff", "BookLife.check_iff", "BookLife.stronger",
            "BookLife.one", "BookLife.two", "BookLife.discrepancy", "BookLife.unique",
            "BookLife.mismatch", "BookLife.minimal105", "BookLife.input",
            "BookLife.witness", "BookLife.incomplete_iff", "BookLife.verdict",
            "BookReprice.terms", "BookReprice.settled", "BookReprice.collectible", "BookReprice.reuse",
            "BookReprice.strict105", "BookReprice.staged105", "BookReprice.strict_exact", "BookReprice.staged_exact",
            "BookReprice.bounds", "BookReprice.determined", "BookReprice.detailed", "BookReprice.read",
            "BookReprice.aligned_iff", "BookReprice.all105", "BookReprice.fullyRevised", "BookReprice.incompatible",
            "BookEarlySale.terms", "BookEarlySale.frozen", "BookEarlySale.split", "BookEarlySale.settled",
            "BookEarlySale.total", "BookEarlySale.bases", "BookEarlySale.valid", "BookEarlySale.unique",
            "BookEarlySale.combined", "BookEarlySale.replay", "BookEarlySale.deterministic",
            "BookEarlySale.reduced", "BookEarlySale.raised", "BookEarlySale.gap", "BookEarlySale.separate",
            "BookFill.dated_ready", "BookFill.dated_fit", "BookFill.dated_works", "BookFill.dated_certificate",
            "BookEarlySale.pre", "BookEarlySale.credit", "BookEarlySale.transfer", "BookEarlySale.dueNow", "BookEarlySale.priorDays", "BookEarlySale.filingChange",
            "BookEarlySale.certifyAt", "BookEarlySale.down105", "BookEarlySale.up105", "BookEarlySale.noFraction",
            "BookEarlySale.edgeConflict", "BookEarlySale.beyond", "BookEarlySale.shortfall", "BookEarlySale.family105",
            "BookEarlySale.adjacent", "BookEarlySale.rebuilt", "BookEarlySale.restored105",
            "BookEarlySale.allPosition", "BookEarlySale.allDoc", "BookEarlySale.paidDoc", "BookEarlySale.allRoute",
            "BookEarlySale.amountRequired", "BookEarlySale.old_iff", "BookEarlySale.estate", "BookEarlySale.rebuilt_iff",
            "BookEarlySale.fixed105", "BookEarlySale.rerouted105", "BookEarlySale.repair105", "BookEarlySale.paidOff",
            "BookEarlySale.noResale", "BookEarlySale.check_iff", "BookEarlySale.decision105", "BookEarlySale.classification",
            "BookEarlySale.emptyDocument", "BookEarlySale.document_iff", "BookEarlySale.report_iff", "BookEarlySale.revenue", "BookEarlySale.amounts105", "BookEarlySale.interval105", "BookEarlySale.examples",
            "BookSettled.project", "BookSettled.counts", "BookFill.empty_certificate", "BookFill.paid_certificate",
            "BookEarlySale.contractFixed", "BookEarlySale.paid101", "BookEarlySale.absent91",
            "BookEarlySale.decisionFor", "BookEarlySale.uniqueCase", "BookEarlySale.noCase",
            "BookEarlySale.populated", "BookEarlySale.settledExamples",
            "BookEarlySale.noticeInput", "BookEarlySale.letterOutcome", "BookEarlySale.ignoreStranger",
            "BookEarlySale.ignorePrefix", "BookEarlySale.noticeWitness", "BookEarlySale.letterSchedule",
            "BookEarlySale.samePosting", "BookEarlySale.letterRow", "BookEarlySale.noticeBalance",
            "BookEarlySale.routeStable", "BookEarlySale.sameBalances", "BookEarlySale.withMail_iff",
            "BookEarlySale.mailed105", "BookEarlySale.mailExamples",
            "BookEarlySale.awardPaid", "BookEarlySale.everyCredit", "BookEarlySale.routes500",
            "BookEarlySale.riskAgreement", "BookEarlySale.riskRow", "BookEarlySale.sameRisk_iff",
            "BookEarlySale.credit105", "BookEarlySale.unique105Award", "BookEarlySale.unknown105",
            "BookEarlySale.preserve105", "BookEarlySale.uncertain105", "BookEarlySale.due105",
            "BookEarlySale.estate105", "BookEarlySale.fullAgreement", "BookEarlySale.examplesAward",
            "BookSeller.sales", "BookSeller.billExact", "BookSeller.reportExact",
            "BookSeller.seller105", "BookSeller.uniqueSeller",
            "BookLodgeClaims.combined105", "BookLodgeClaims.unique105", "BookLodgeClaims.unknown105",
            "BookLodgeClaims.stable105", "BookLodgeClaims.invariant105", "BookLodgeClaims.designated105",
            "BookLodgeScale.original105", "BookLodgeScale.least105", "BookLodgeScale.failure105",
            "BookLodgeScale.compare105", "BookLodgeScale.receipt105", "BookLodgeScale.query105",
            "BookJointRecords.joint105", "BookJointRecords.compatible105", "BookJointRecords.core105",
            "BookJointRecords.triples105", "BookJointRecords.receiptTriples105",
            "BookJointRecords.five105", "BookJointRecords.sharp105", "BookJointRecords.sharpFive105",
            "BookRuleClosure.priceCriterion", "BookRuleClosure.failure", "BookRuleClosure.input105",
            "BookRuleClosure.closure105", "BookRuleClosure.identify105", "BookRuleClosure.diagnosis105",
            "BookSourceOrders.uniform105", "BookSourceOrders.stable105", "BookSourceOrders.once105",
            "BookSourceOrders.each105", "BookSourceOrders.moving105", "BookSourceOrders.same105",
            "BookSourceOrders.gap105", "BookSourceOrders.clash105", "BookSourceOrders.shared105",
            "BookSharedSources.joint105", "BookSharedSources.after105", "BookSharedSources.before105",
            "BookSharedSources.conflict105", "BookSharedSources.repeated105", "BookSharedSources.restored105",
            "BookSharedSources.impossible105", "BookSharedSources.incompatible105",
            "BookAuthorSources.each105", "BookAuthorSources.independent105", "BookAuthorSources.once105", "BookAuthorSources.contrast105",
            "BookAuthorSources.after105", "BookAuthorSources.before105", "BookAuthorSources.defaultSheet",
            "BookCoercion.default_author", "BookCoercion.author_restriction",
            "BookRepairDefault.exactChange", "BookRepairDefault.simultaneous",
            "BookRepairDefault.allDays", "BookRepairDefault.repair105", "BookRepairDefault.paired105",
            "BookRemedyRegister.bounds105", "BookRemedyRegister.exact105", "BookRemedyRegister.different105",
            "BookRemedyRegister.verdict105", "BookRemedyRegister.unknown105", "BookRemedyRegister.fixed105",
            "BookRemedyRegister.absence105", "BookRemedyRegister.noDoubleRecovery",
            "BookChoiceGroups.exact105", "BookChoiceGroups.some105", "BookChoiceGroups.every105",
            "BookChoiceGroups.strict105", "BookChoiceGroups.conflict105", "BookChoiceGroups.buyer105",
            "BookChoiceGroups.same105", "BookChoiceGroups.rival105", "BookChoiceGroups.default105",
            "BookChoiceGroups.shared105", "BookChoiceGroups.accepted105",
            "BookPrioritySheet.joint105", "BookPrioritySheet.decision105", "BookPrioritySheet.audit105",
            "BookPrioritySheet.pair105", "BookPrioritySheet.distinction105",
            "BookNamedBond.common105", "BookNamedBond.decision105", "BookNamedBond.crossing105",
            "BookNamedBond.pair105", "BookNamedBond.forms105", "BookNamedBond.mistaken105",
            "BookNamedBond.examples105", "BookNamedBond.boundary105",
            "BookPactRegister.together105", "BookPactRegister.decision105", "BookPactRegister.named105",
            "BookPactRegister.pair105", "BookPactRegister.post105", "BookPactRegister.complete105",
            "BookPactRegister.reorder105", "BookPactRegister.future105", "BookPactRegister.test105",
            "BookPactRegister.notice105", "BookPactRegister.swapped105", "BookPactRegister.parties105",
            "BookCostRegister.together105", "BookCostRegister.decision105", "BookCostRegister.pair105",
            "BookCostRegister.future105", "BookCostRegister.gaps105", "BookCostRegister.examples105",
            "BookActRegister.together105", "BookActRegister.decision105", "BookActRegister.pair105",
            "BookActRegister.future105", "BookActRegister.boundary105", "BookActRegister.distinguish105",
            "BookActRegister.readings105", "BookActRegister.private105", "BookActRegister.examples105", "BookActRegister.open105",
            "BookPartRegister.together105", "BookPartRegister.decision105", "BookPartRegister.pair105",
            "BookPartRegister.two105", "BookPartRegister.refusal105", "BookPartRegister.replaceSources105",
            "BookPartRegister.examples105", "BookPartRegister.sharp105",
            "BookReceiveRegister.together105", "BookReceiveRegister.decision105", "BookReceiveRegister.pair105",
            "BookReceiveRegister.complete105", "BookReceiveRegister.eventual105", "BookReceiveRegister.actual105",
            "BookReceiveRegister.daily105", "BookReceiveRegister.histories105", "BookReceiveRegister.examples105",
            "BookReceiveRegister.later105",
            "BookThirdRegister.together105", "BookThirdRegister.decision105", "BookThirdRegister.pair105",
            "BookThirdRegister.inputs105", "BookThirdRegister.priority105", "BookThirdRegister.part105",
            "BookThirdRegister.alternatives105", "BookThirdRegister.examples105", "BookThirdRegister.boundary105",
            "BookTermRegister.together105", "BookTermRegister.decision105", "BookTermRegister.pair105",
            "BookTermRegister.crossing105", "BookTermRegister.periods105",
            "BookTermRegister.examples105", "BookTermRegister.persistence105",
            "BookEarlyRegister.together105", "BookEarlyRegister.decision105", "BookEarlyRegister.pair105",
            "BookEarlyRegister.contrast105", "BookEarlyRegister.regime105",
            "BookEarlyRegister.examples105", "BookEarlyRegister.boundary105",
            "BookSiteRegister.together105", "BookSiteRegister.decision105", "BookSiteRegister.pair105",
            "BookSiteRegister.site105", "BookSiteRegister.wire105", "BookSiteRegister.refusal105",
            "BookSiteRegister.examples105", "BookSiteRegister.boundary105",
            "BookFXRegister.together105", "BookFXRegister.decision105", "BookFXRegister.pair105",
            "BookFXRegister.profiles105", "BookFXRegister.amount105", "BookFXRegister.variation105", "BookFXRegister.bridge105",
            "BookFXRegister.examples105", "BookFXRegister.boundary105",
            "BookYieldRegister.together105", "BookYieldRegister.decision105", "BookYieldRegister.pair105",
            "BookYieldRegister.atPrice105", "BookYieldRegister.missing105", "BookYieldRegister.persists105",
            "BookYieldRegister.payment105", "BookYieldRegister.stable105", "BookYieldRegister.interval105",
            "BookYieldRegister.examples105", "BookYieldRegister.boundary105",
            "BookLivingRegister.together105", "BookLivingRegister.decision105", "BookLivingRegister.pair105",
            "BookLivingRegister.onSheet105", "BookLivingRegister.separated105", "BookLivingRegister.merged105",
            "BookLivingRegister.claim105", "BookLivingRegister.examples105", "BookLivingRegister.boundary105",
            "BookQueuePeriods.together105", "BookQueuePeriods.decision105", "BookQueuePeriods.pair105",
            "BookQueuePeriods.residual105", "BookQueuePeriods.security105",
            "BookQueuePeriods.examples105", "BookQueuePeriods.boundary105",
            "BookElectionCourse.together105", "BookElectionCourse.decision105", "BookElectionCourse.pair105",
            "BookElectionCourse.late105", "BookElectionCourse.agreement105",
            "BookElectionCourse.examples105", "BookElectionCourse.boundary105",
            "BookSharedMatrix.qualify105", "BookSharedMatrix.decision105", "BookSharedMatrix.small105",
            "BookSharedMatrix.balance105", "BookSharedMatrix.witness105", "BookSharedMatrix.exception105",
            "BookSharedMatrix.ordinary105", "BookSharedMatrix.examples105", "BookSharedMatrix.boundary105",
            "BookSolidaryCuts.decision105", "BookSolidaryCuts.total105", "BookSolidaryCuts.assess105",
            "BookSolidaryCuts.extension105", "BookSolidaryCuts.gap105", "BookSolidaryCuts.forced105",
            "BookSolidaryCuts.individual105", "BookSolidaryCuts.examples105", "BookSolidaryCuts.boundary105",
            "BookRecourseCuts.decision105", "BookRecourseCuts.payer105", "BookRecourseCuts.fixed105",
            "BookRecourseCuts.amount105", "BookRecourseCuts.balance105", "BookRecourseCuts.short105",
            "BookRecourseCuts.examples105", "BookRecourseCuts.boundary105",
            "BookCreditorCuts.decision105", "BookCreditorCuts.broader105", "BookCreditorCuts.gap105",
            "BookCreditorCuts.balance105", "BookCreditorCuts.separate105",
            "BookCreditorCuts.examples105", "BookCreditorCuts.boundary105",
            "BookDepositCuts.decision105", "BookDepositCuts.blocked105", "BookDepositCuts.conflict105",
            "BookDepositCuts.balance105", "BookDepositCuts.return105", "BookDepositCuts.distribute105",
            "BookDepositCuts.examples105", "BookDepositCuts.boundary105",
            "BookTriggerCuts.decision105", "BookTriggerCuts.pairs105", "BookTriggerCuts.forced105",
            "BookTriggerCuts.split105", "BookTriggerCuts.gap105", "BookTriggerCuts.recover105",
            "BookTriggerCuts.examples105", "BookTriggerCuts.boundary105",
            "BookExchangeCuts.decision105", "BookExchangeCuts.refusal105", "BookExchangeCuts.risk105",
            "BookExchangeCuts.examples105", "BookExchangeCuts.contrast105", "BookExchangeCuts.boundary105",
            "BookAccessoryCuts.decision105", "BookAccessoryCuts.recovery105", "BookAccessoryCuts.extension105",
            "BookAccessoryCuts.difference105", "BookAccessoryCuts.loan105",
            "BookAccessoryCuts.examples105", "BookAccessoryCuts.boundary105",
            "BookPenaltyCuts.decision105", "BookPenaltyCuts.base105", "BookPenaltyCuts.range105",
            "BookPenaltyCuts.forecast105","BookPenaltyCuts.examples105","BookPenaltyCuts.boundary105",
            "BookSuretyCuts.decision105", "BookSuretyCuts.release105", "BookSuretyCuts.waiver105",
            "BookSuretyCuts.examples105","BookSuretyCuts.boundary105",
            "BookSubrogCuts.decision105", "BookSubrogCuts.interval105",
            "BookSubrogCuts.examples105","BookSubrogCuts.boundary105",
            "BookWarningCuts.decision105", "BookWarningCuts.payment105", "BookWarningCuts.grounded105", "BookWarningCuts.sale105",
            "BookWarningCuts.examples105","BookWarningCuts.boundary105",
            "BookDischargeCuts.decision105", "BookDischargeCuts.principal105", "BookDischargeCuts.priority105",
            "BookDischargeCuts.examples105","BookDischargeCuts.transferred105","BookDischargeCuts.mismatch105",
            "BookDischargeCuts.corrected105","BookDischargeCuts.boundary105",
            "BookPromiseCuts.decision105", "BookPromiseCuts.compare105","BookPromiseCuts.unique105",
            "BookPromiseCuts.examples105","BookPromiseCuts.trial105","BookPromiseCuts.boundary105",
            "BookAutonomyCuts.decision105", "BookAutonomyCuts.inverse105","BookAutonomyCuts.unique105",
            "BookAutonomyCuts.examples105","BookAutonomyCuts.recover105","BookAutonomyCuts.boundary105",
            "BookRevokeCuts.decision105", "BookRevokeCuts.unique105",
            "BookRevokeCuts.examples105","BookRevokeCuts.timing105","BookRevokeCuts.boundary105",
            "BookPairCuts.decision105", "BookPairCuts.unique105",
            "BookPairCuts.examples105","BookPairCuts.transfer105","BookPairCuts.earlier105","BookPairCuts.boundary105",
            "BookDispatchCuts.decision105", "BookDispatchCuts.unique105",
            "BookDispatchCuts.examples105","BookDispatchCuts.timing105","BookDispatchCuts.boundary105",
            "BookReviewCuts.decision105", "BookReviewCuts.unique105",
            "BookReviewCuts.examples105","BookReviewCuts.calendar105","BookReviewCuts.boundary105",
            "BookPauseCuts.decision105", "BookPauseCuts.unique105",
            "BookPauseCuts.examples105","BookPauseCuts.losses105","BookPauseCuts.conserved105","BookPauseCuts.boundary105",
            "BookCloseCuts.decision105", "BookCloseCuts.unique105",
            "BookCloseCuts.examples105","BookCloseCuts.inverse105","BookCloseCuts.requiresComplete","BookCloseCuts.boundary105",
            "BookEarnestCuts.decision105", "BookEarnestCuts.ambiguous105",
            "BookEarnestCuts.examples105","BookEarnestCuts.uniqueBasis","BookEarnestCuts.proved","BookEarnestCuts.boundary105",
            "BookAssetCuts.decision105", "BookAssetCuts.overlap105",
            "BookAssetCuts.examples105","BookAssetCuts.alternative105","BookAssetCuts.reconciled","BookAssetCuts.boundary105",
            "BookPaperCuts.decision105", "BookPaperCuts.joint105",
            "BookPaperCuts.examples105","BookPaperCuts.limits105","BookPaperCuts.unique105","BookPaperCuts.finished105","BookPaperCuts.half105","BookPaperCuts.ownRequiresBalance","BookPaperCuts.boundary105",
            "BookAssentCuts.decision105", "BookAssentCuts.inverse105",
            "BookAssentCuts.examples105","BookAssentCuts.unique105","BookAssentCuts.eligible","BookAssentCuts.adverse","BookAssentCuts.sameReport","BookAssentCuts.boundary105",
            "BookDateCuts.decision105", "BookDateCuts.examples105","BookDateCuts.preserved","BookDateCuts.unchanged","BookDateCuts.separate","BookDateCuts.boundary105",
            "BookPriceCuts.decision105", "BookPriceCuts.examples105","BookPriceCuts.before105","BookPriceCuts.after105","BookPriceCuts.inverse105","BookPriceCuts.boundary105",
            "BookRiskCuts.decision105", "BookRiskCuts.examples105","BookRiskCuts.bounds105","BookRiskCuts.costRule","BookRiskCuts.risks","BookRiskCuts.boundary105",
            "BookIncomingCuts.decision105", "BookIncomingCuts.examples105","BookIncomingCuts.distinguish105","BookIncomingCuts.handoff","BookIncomingCuts.payments","BookIncomingCuts.boundary105",
            "BookPackageCuts.decision105", "BookPackageCuts.examples105","BookPackageCuts.inverse105","BookPackageCuts.inventory","BookPackageCuts.security","BookPackageCuts.boundary105",
            "BookLossCuts.decision105", "BookLossCuts.examples105","BookLossCuts.inverse105","BookLossCuts.splitAward","BookLossCuts.compatible","BookLossCuts.boundary105",
            "BookBalanceCuts.decision105", "BookBalanceCuts.examples105","BookBalanceCuts.inverse105","BookBalanceCuts.cleared","BookBalanceCuts.episode","BookBalanceCuts.boundary105",
            "BookFaultCuts.decision105", "BookFaultCuts.examples105","BookFaultCuts.inverse105","BookFaultCuts.route","BookFaultCuts.reduction","BookFaultCuts.boundary105",
            "BookEndCuts.decision105", "BookEndCuts.examples105","BookEndCuts.inverse105","BookEndCuts.branches","BookEndCuts.timing","BookEndCuts.boundary105",
            "BookAuthorSources.repeated105", "BookAuthorSources.restored105", "BookAuthorSources.incompatible105"]
    print("namespace Obligations.Audit.BookJointTheory")
    print("def reviewedPoints := And.intro", pair(["Obligations.Audit." + n for n in core]),
          pair([proofs[k] for k in out]))
    print("""def statementOf {p : Prop} (_ : p) : Prop := p
def theory : Prop := statementOf reviewedPoints
theorem reviewed105 : all105 theory := author105 (theory := theory) reviewedPoints
theorem complete105 : all105 theory ∧ byReading theory ∧ histories theory ∧ casesChecked theory := by
  have both : byReading theory := readings105 (t := theory) reviewedPoints
  exact ⟨reviewed105,both,histories105 both,controls105 both⟩
#print axioms reviewedPoints
#print axioms reviewed105
#print axioms complete105
end Obligations.Audit.BookJointTheory""")
    sys.exit()
print("# Сверка отдельных положений книги с Lean\n")
print(f"Для каждой из {len(out)} позиций указано одно проверенное положение. "
      f"Использовано {len(set(proofs.values()))} разных теорем. "
      "Одна теорема может относиться к нескольким пунктам. "
      "Разбор параграфа может содержать дополнительные доказательства.\n")
print("После номера главы и параграфа идут пункт и при наличии вложенный номер. "
      "Знак § обозначает параграф без нумерованных пунктов. "
      "Координаты взяты из [указателя PDF](BookText.md). "
      "Ссылка на теорему относится только к указанному вопросу.\n")
print("В [методике](BookText.md) приведены команды проверки и границы общего вывода.\n")
print("| Позиция | Страница и строка | Разбор § | Ссылка на Lean | Границы проверки |")
print("|---|---|---|---|---|")
for key, (p, report) in out.items():
    claim = claims[key]
    print(f"| {key} | {p} | [Разбор]({report}) | {claim} |")
